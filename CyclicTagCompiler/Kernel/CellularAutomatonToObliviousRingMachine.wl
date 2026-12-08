(* ::Package:: *)

(* ::Title:: *)
(*Cellular automaton to oblivious ring machine*)


(* ::Text:: *)
(*The ring machine sweeps along the tape. At each step it reads a window of diameter 2 r + 1 cells,*)
(*writes the cellular automaton's new value into the first cell of the window, and moves one cell on.*)
(*So after one sweep the new row is shifted r cells to the left of the old one.*)
(**)
(*By default the tape has exactly tapeLength cells and wraps around, so the cells near the end*)
(*of the tape see already-updated neighbors and the reliable region shrinks by 2 r cells each step.*)
(*With "InfiniteSteps" -> True the tape gets 2 r extra cells in front. Before each sweep the ring machine*)
(*copies the first 2 r cells of the tape into them. The windows at the end of the sweep wrap around into*)
(*these copies and so see old values, which emulates the cyclic cellular automaton exactly.*)
(**)
(*With "Optimization" -> "MultiCells" a sweep rewrites several cells per step instead of one. A step that rewrites*)
(*b cells reads a window of b + 2 r cells and moves b cells on, so a sweep takes about tapeLength / b steps.*)
(*Reading more cells at once needs exponentially more cyclic tag appendants to select among the windows,*)
(*so there is a best b, and it depends on the tape length, the diameter and the number of colors.*)
(*Both halves of a sweep work this way: the half that refreshes the 2 r copies and the half that rewrites*)
(*the tape. Their costs add and neither depends on the other's block size, so each picks its own.*)
(*A sweep ends each half with one shorter step for whatever does not divide evenly, which keeps the tape*)
(*length the caller asked for and costs less than padding the tape up to a multiple would.*)


BeginPackage["EricJamesParfitt`CyclicTagCompiler`"];


Begin["`Private`"];


(* ::Section:: *)
(*Choosing how many cells to rewrite per step*)


(*Note, before the "Optimization" -> "MultiCells" optimization, everything was working, but I spent way too much time trying to find the best way to optimize
	cells. I ended up deciding between just giving up on the best optimization for now and ended up letting an AI do much of the optimization step. That would be 
	much of this section and the next. Almost all of the rest of the code in this paclet was written manually by me though just to say. That said, there's still
	a bit more optimization that could be done here I believe.*)


(* The appendants one ring machine step contributes to the compiled cyclic tag system. A step that
   rewrites `blocks` cells reads a window of blocks + diameter - 1 cells and advances `blocks`, so the
   padding steps and the tape steps cost the same function of their block size. *)
cyclicTagStepCost[states_Integer, diameter_Integer, tapeSize_Integer, blocks_Integer] :=
	states ((2 tapeSize - diameter) + 
		2 states^(blocks + diameter - 2))


(* Half a sweep advances `span` cells in steps of `blocks`, ending with one shorter step for the
   remainder when the block size does not divide the span. *)
cyclicTagPhaseCost[states_Integer, diameter_Integer, tapeSize_Integer, span_Integer, blocks_Integer] :=
	With[{wholeSteps = Quotient[span, blocks], 
			remainder = Mod[span, blocks]},
		wholeSteps cyclicTagStepCost[states, diameter, tapeSize, blocks] +
			If[remainder === 0, 
				0, 
				cyclicTagStepCost[states, diameter, tapeSize, remainder]]]


(* Past this block size one step alone costs more than the whole half sweep does one cell at a time,
   so the best block size is below it. IntegerLength gives the bound without inexact arithmetic. *)
blockCandidates[states_Integer, diameter_Integer, tapeSize_Integer, span_Integer] :=
	Range @
		Min[
			span,
			Max[1, 
				IntegerLength[span *
					cyclicTagStepCost[states, diameter, tapeSize, 1], 
				states]]]


(* The block size that makes the compiled cyclic tag system smallest. The cost rises exponentially
   in the block size, so the candidates are few and the search is exact. *)
bestBlocks[states_Integer, diameter_Integer, tapeSize_Integer, span_Integer?Positive] :=
	First @
		MinimalBy[
			blockCandidates[states, diameter, tapeSize, span],
			cyclicTagPhaseCost[states, diameter, tapeSize, span, #] &]


(* A half sweep with nothing to advance takes no steps, whatever the block size. *)
bestBlocks[_Integer, _Integer, _Integer, 0] = 1;


(* The number of ring machine steps in one sweep, which is also how far apart the rows of a sweep
   are in the ring machine's history. *)
caSweepLength[_Integer, _Integer, tapeLength_Integer, False, _] := tapeLength


caSweepLength[_Integer, diameter_Integer, tapeLength_Integer, True, False] :=
	diameter - 1 + tapeLength


caSweepLength[states_Integer, diameter_Integer, tapeLength_Integer, True, True] :=
	With[{tapeSize = tapeLength + diameter - 1},
		Ceiling[(diameter - 1) / 
				bestBlocks[states, diameter, tapeSize, diameter - 1]] +
			Ceiling[tapeLength / bestBlocks[states, diameter, tapeSize, tapeLength]]]


(* ::Section:: *)
(*The steps of a sweep*)


(* The rule step that writes the new value of a window into its first cell. *)
cAWindowRule[lhs : {_, rest___} -> rhs_] := lhs -> {rhs, rest}


(* The new values of the first `blocks` cells of one window. The new value of cell i is the cellular
   automaton's value for the diameter cells starting at i, which is why a window that rewrites
   `blocks` cells has to be blocks + diameter - 1 cells long. *)
cAWindowCells[values_Association, blocks_Integer, diameter_Integer][window_List] :=
	Table[
		values[window[[cell ;; cell + diameter - 1]]], 
		{cell, blocks}]


(* The rule for one window: its first `blocks` cells rewritten, and the cells past them left as they
   are, since those were only read as neighbors. *)
cAWindowCellsRule[values_Association, blocks_Integer, diameter_Integer][window_List] :=
	window ->
		Join[
			cAWindowCells[values, blocks, diameter][window],
			window[[blocks + 1 ;;]]]


(* The step that rewrites the first `blocks` cells of its window and advances that far. *)
cAWindowStep[expandedRule_List, 1, _Integer] := cAWindowRule /@ expandedRule


cAWindowStep[expandedRule_List, blocks_Integer, diameter_Integer] :=
	With[{
			values = Association[expandedRule],
			colors = Reverse @ Union @ Flatten @ Keys[expandedRule]},
		{cAWindowCellsRule[values, blocks, diameter] /@ 
				Tuples[colors, blocks + diameter - 1],
			blocks}]


(* One window with `blocks` of its copies refreshed: the last `blocks` cells are copied over the
   first `blocks`, and the cells between them are left alone. The two groups never overlap, because
   a window is blocks + diameter - 1 cells and blocks is at most diameter - 1. *)
cAWrapCells[blocks_Integer, diameter_Integer][window_List] :=
	With[{refreshed = Take[window, -blocks]},
		Join[refreshed, window[[blocks + 1 ;; diameter - 1]], refreshed]]


(* The function step that copies the last cell of a window to its first. *)
cAWrapStep[states_Integer, diameter_Integer, 1] :=
	{Replace[{_, x___, y_} :> {y, x, y}], states, diameter}


(* The function step that refreshes `blocks` copies at once. *)
cAWrapStep[states_Integer, diameter_Integer, blocks_Integer] :=
	{{cAWrapCells[blocks, diameter], states, blocks + diameter - 1}, blocks}


(* Half a sweep: whole steps of `blocks` cells, then one shorter step for what is left over. The
   offsets add up to `span` either way, so the sweep still comes back to where it started. *)
cAPhase[step_, span_Integer, blocks_Integer] :=
	Join[
		Table[step[blocks], Quotient[span, blocks]],
		If[
			Mod[span, blocks] === 0, 
			{}, 
			{step[Mod[span, blocks]]}]]


(* ::Section:: *)
(*The compilation*)


Options[CellularAutomatonToObliviousRingMachineRule] = {"InfiniteSteps" -> False, "Optimization" -> "MultiCells"};


CellularAutomatonToObliviousRingMachineRule[rule_, tapeLength : _Integer | None : None, tapeStates_Integer : 2, OptionsPattern[]] :=
	With[{expandedRule = cellularAutomatonRuleExpand[rule]},
		{
			diameter = Length @ First @ Keys[expandedRule],
			states = maxStates[expandedRule, tapeStates],
			infiniteStepsQ = OptionValue["InfiniteSteps"]},
		{multiCellsQ =
			optimizationQ[OptionValue["Optimization"], "MultiCells"] &&
				infiniteStepsQ && IntegerQ[tapeLength]},
		{tapeSize = If[multiCellsQ, tapeLength + diameter - 1, tapeLength]},
		{
			blocks = 
				If[multiCellsQ, 
					bestBlocks[states, diameter, tapeSize, tapeLength], 
					1],
			wrapBlocks = 
				If[multiCellsQ, 
					bestBlocks[states, diameter, tapeSize, diameter - 1], 
					1]},
		If[infiniteStepsQ,
			Join[
				cAPhase[
					cAWrapStep[states, diameter, #] &, 
					diameter - 1, 
					wrapBlocks],
				cAPhase[
					cAWindowStep[expandedRule, #, diameter] &, 
					tapeLength, 
					blocks]],
			{cAWindowStep[expandedRule, blocks, diameter]}]] /;
	optimizationSettingQ[OptionValue["Optimization"]]


Options[CellularAutomatonToObliviousRingMachineInit] = Options[CellularAutomatonToObliviousRingMachineRule];


(* The tape is the initial condition with the copies in front. Multi-cell steps do not change its
   length, because each half of a sweep ends with a shorter step instead of padding the tape out. *)
CellularAutomatonToObliviousRingMachineInit[init : {___Integer}, r : _Rational | _Integer : 1, OptionsPattern[]] :=
	If[OptionValue["InfiniteSteps"],
		ArrayPad[init, {cellularAutomatonDiameter[r] - 1, 0}],
		init] /;
	optimizationSettingQ[OptionValue["Optimization"]]


Options[CellularAutomatonToObliviousRingMachineSteps] = Options[CellularAutomatonToObliviousRingMachineRule];


(* One cellular automaton step is one sweep of the ring machine around its tape. *)
CellularAutomatonToObliviousRingMachineSteps[steps_Integer?NonNegative, tapeLength_Integer?NonNegative, r : _Rational | _Integer : 1, states_Integer : 2, 
		OptionsPattern[]] :=
	steps *
		caSweepLength[
			states,
			cellularAutomatonDiameter[r],
			tapeLength,
			OptionValue["InfiniteSteps"],
			optimizationQ[OptionValue["Optimization"], "MultiCells"]]


Options[DecodeObliviousRingMachineToCellularAutomaton] = Options[CellularAutomatonToObliviousRingMachineRule];


(* With "InfiniteSteps" -> True, drop the extra cells and undo the shift of each sweep.
   Otherwise keep only the cells that never saw an updated neighbor: 2 r fewer each step,
   so there are rows only while some cells are left. *)
DecodeObliviousRingMachineToCellularAutomaton[history : {___List}, r : _Rational | _Integer : 1, states_Integer : 2, OptionsPattern[]] :=
	With[{
			diameter = cellularAutomatonDiameter[r],
			infiniteStepsQ = OptionValue["InfiniteSteps"],
			tapeSize = Length @ First[history]},
		{sweepLength =
			caSweepLength[
				states,
				diameter,
				If[infiniteStepsQ, tapeSize - diameter + 1, tapeSize],
				infiniteStepsQ,
				optimizationQ[OptionValue["Optimization"], "MultiCells"]]},
		{sweeps = history[[;; ;; sweepLength]]},
		If[infiniteStepsQ,
			ResourceFunction["ArraySkew"][
				sweeps[[All, diameter ;;]],
				Ceiling[r]],
			MapIndexed[
				#1[[;; -((diameter - 1) (First[#2] - 1) + 1)]] &,
				sweeps[[1 ;;
					UpTo[
						Quotient[
								tapeSize - 1,
								diameter - 1] +
							1]]]]]] /;
	optimizationSettingQ[OptionValue["Optimization"]]


End[];


EndPackage[];
