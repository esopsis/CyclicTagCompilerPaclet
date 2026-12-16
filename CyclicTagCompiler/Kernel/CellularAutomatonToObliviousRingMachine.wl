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
(*With "EdgeSync" -> True the tape gets 2 r extra cells in front. Before each sweep the ring machine*)
(*copies the first 2 r cells of the tape into them. The windows at the end of the sweep wrap around into*)
(*these copies and so see old values, which emulates the cyclic cellular automaton exactly.*)


BeginPackage["EricJamesParfitt`CyclicTagCompiler`"];


Begin["`Private`"];


windowRulePart[rule_, radius : _Integer|_Rational, blocks_Integer][input_List]:=
	input -> Join[
		CellularAutomaton[rule][input][[
			Ceiling[radius]+1;;
				blocks+Ceiling[radius]]],
		input[[blocks+1 ;;]]]


cAWindowRule[rule_, states_Integer, radius : _Integer | _Rational, blocks_Integer, skips_Integer]:=
	{
		windowRulePart[rule, radius, blocks] /@
			Tuples[
				Range[0, states - 1],
				blocks + cellularAutomatonDiameter[radius] - 1],
		skips}


cAWrapStep[states_Integer, diameter_Integer, blocks_Integer] :=
	With[{pad = Max[blocks, diameter - 1]},
		{
			{
				Replace[{Repeated[_, {pad}], y___} :> 
					Join[{y}[[;; pad]], {y}]],
				{}, 
				2 pad},
			pad}]


Options[CellularAutomatonToObliviousRingMachineRule] = {"EdgeSync" -> False};


CellularAutomatonToObliviousRingMachineRule[rule_, tapeLength : _Integer | None : None, tapeStates_Integer : 2, OptionsPattern[]] :=
	With[
		{expandedRule = cellularAutomatonRuleExpand[rule]},
		{states = maxStates[expandedRule, tapeStates]},
		{radius = ruleToRadius[expandedRule]},
		{blocks = offsetImprove[tapeLength, states, radius]},
		{windowRule = cAWindowRule[rule, states, radius, blocks, blocks]},
		If[
			OptionValue["EdgeSync"],
				{
					cAWrapStep[states, cellularAutomatonDiameter[radius], blocks],
					Splice @ Table[windowRule, Quotient[tapeLength, blocks]],
					cAWindowRule[rule, states, radius, blocks, Mod[tapeLength, blocks]]}
				,
				{windowRule}]]


Options[CellularAutomatonToObliviousRingMachineInit] = Options[CellularAutomatonToObliviousRingMachineRule];


CellularAutomatonToObliviousRingMachineInit[init : {___Integer}, states_Integer : 2, r : _Rational | _Integer : 1, OptionsPattern[]] :=
	With[{blocks = 
		offsetImprove[Length[init], 
			Max[init + 1, states], r]},
	If[
		OptionValue["EdgeSync"],
		ArrayPad[init,
			{Max[blocks, cellularAutomatonDiameter[r] - 1],
				0}],
		CenterArray[init, 
			Ceiling[Length[init], blocks]]]]


Options[CellularAutomatonToObliviousRingMachineSteps] = Options[CellularAutomatonToObliviousRingMachineRule];


CellularAutomatonToObliviousRingMachineSteps[steps_Integer?NonNegative, tapeLength_Integer?NonNegative, states_Integer : 2, r : _Rational | _Integer : 1, 
		OptionsPattern[]] :=
	With[{blocks = offsetImprove[tapeLength, states, r]},
		steps *
			If[OptionValue["EdgeSync"], 
				Quotient[tapeLength, blocks] + 2,
				Ceiling[tapeLength, blocks] / blocks]]


Options[DecodeObliviousRingMachineToCellularAutomaton] = Options[CellularAutomatonToObliviousRingMachineRule];


DecodeObliviousRingMachineToCellularAutomaton[history : {___List}, states_Integer : 2, r : _Rational | _Integer : 1, cATapeLength_Integer,
		OptionsPattern[]] :=
	With[{blocks = offsetImprove[cATapeLength, states, r]},
		{
			diameter = cellularAutomatonDiameter[r],
			sweeps = 
				history[[;; ;; 
					If[OptionValue["EdgeSync"],
						Quotient[cATapeLength, blocks] + 2,
						Length @ First[history] / blocks]]]},
		If[OptionValue["EdgeSync"],
			ResourceFunction["ArraySkew"][
				sweeps[[All, Max[blocks, diameter - 1] + 1 ;;]],
				Ceiling[r]],
			MapIndexed[
				#1[[;; -((diameter - 1) (First[#2] - 1) + 1)]] &,
				sweeps[[1 ;; 
					UpTo[
						Quotient[
								Length[First[history]] - 1, 
								diameter - 1] + 
							1]]]]]]


End[];


EndPackage[];
