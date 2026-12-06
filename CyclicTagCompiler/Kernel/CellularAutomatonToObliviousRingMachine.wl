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


BeginPackage["EricJamesParfitt`CyclicTagCompiler`"];


Begin["`Private`"];


naryCyclicTagStepCount[states_,diameter_,tapeSize_,offset_]:=tapeSize (-2+2 states^(diameter+offset)-diameter+2 tapeSize) / offset


minStepsFormula=Replace[\[FormalO],First@Quiet[Solve[D[naryCyclicTagStepCount[\[FormalS], \[FormalD], \[FormalT], \[FormalO]], \[FormalO]] == 0, \[FormalO]],Solve::ifun]]


bestOffset[states_Integer,diameter_Integer,tapeSize_Integer]:=minStepsFormula/.{\[FormalS]->states,\[FormalD]->diameter,\[FormalT]->tapeSize}


divisibilityChecker[bestOffset_,states_Integer,diameter_Intege][tapeSize_]:=
Which[
Divisible[tapeSize,bestOffset-1],
naryCyclicTagStepCount[states,diameter,tapeSize,bestOffset-1],
Divisible[tapeSize,bestOffset],
naryCyclicTagStepCount[states,diameter,tapeSize,bestOffset],
True,
Infinity]


bestTapeSize[states_Integer,diameter_Integer,t_Integer?NonNegative]:=
First@
With[
{offsetCeiling=Ceiling@bestOffset[states,diameter,t]},
MinimalBy[
Range[t,t+offsetCeiling-1],
divisibilityChecker[offsetCeiling,states,diameter]
]]


bestBlocks[rule_List,tapeStates_Integer,diameter_Integer,oldTapeSize_Integer]:=With[{states=maxStates[rule, tapeStates]},
Round@bestOffset[states,diameter,bestTapeSize[states,diameter,oldTapeSize]]]


(*cAWindowRule[chunks_Integer][rules_List]:=Replace[Transpose[List@@@rules],{lhss_,rhss_}:>Catenate[lhss]->Join[rhss,Catenate[lhss][[Length[rhss]+1;;]]]]*)


(* The function step that copies the last cell of a window to its first. *)
cAWrapStep[states_Integer, diameter_Integer,chunks_Integer] :=
	{Replace[{_, x___, y_} :> {y, x, y}], states, chunks + diameter - 1}


Options[CellularAutomatonToObliviousRingMachineRule] = {"InfiniteSteps" -> False,"Optimization"->"MultiCells"};


cAWindowRule[rule_,blocks_]:=#->Join[CellularAutomaton[rule][#][[;;blocks]],#[[blocks+1;;]]]&/@Tuples[{1,0},blocks+2]


CellularAutomatonToObliviousRingMachineRule[
		rule_,
		tapeLength : _Integer | None : None,
		tapeStates_Integer : 2,
		OptionsPattern[]] :=
	With[{expandedRule = cellularAutomatonRuleExpand[rule]},
		{diameter = Length@First@Keys[expandedRule]},
		{blocks=If[OptionValue["Optimization"]==="MultiCells",bestBlocks[expandedRule,tapeStates,diameter,tapeLength],1]},
		With[{
				windowRule = cAWindowRule[rule, blocks]},
			If[OptionValue["InfiniteSteps"],
				Join[
					Table[
						cAWrapStep[maxStates[expandedRule, tapeStates], diameter, blocks], 
						blocks * diameter - 1],
					Table[windowRule, tapeLength-(blocks-1)]],
				{windowRule}]]]


Options[CellularAutomatonToObliviousRingMachineInit] = Options[CellularAutomatonToObliviousRingMachineRule];


CellularAutomatonToObliviousRingMachineInit[
		init : {___Integer},
		r : _Rational | _Integer : 1,
		states_Integer:2,
		OptionsPattern[]] :=
	Which[
		!OptionValue["InfiniteSteps"],
		init,
		OptionValue["Optimization"]==="MultiCells",
		PadRight[init,bestTapeSize[states,cellularAutomatonDiameter[r],Length[init]]],
		True,
		ArrayPad[init, {cellularAutomatonDiameter[r] - 1, 0}]]


Options[CellularAutomatonToObliviousRingMachineSteps] = Options[CellularAutomatonToObliviousRingMachineRule];


(* One cellular automaton step is one sweep of the ring machine around its tape. *)
CellularAutomatonToObliviousRingMachineSteps[
		steps_Integer?NonNegative,
		tapeLength_Integer?NonNegative,
		r : _Rational | _Integer : 1,
		states_Integer:2,
		OptionsPattern[]] :=
	steps Which[!OptionValue["InfiniteSteps"],tapeLength,OptionValue["Optimization"]==="MultiCells",True,bestTapeSize[states,tapeLength]]


Options[DecodeObliviousRingMachineToCellularAutomaton] = {"InfiniteSteps" -> False};


(* With "InfiniteSteps" -> True, drop the extra cells and undo the shift of each sweep.
   Otherwise keep only the cells that never saw an updated neighbor: 2 r fewer each step,
   so there are rows only while some cells are left. *)
DecodeObliviousRingMachineToCellularAutomaton[
		history : {___List},
		r : _Rational | _Integer : 1,
		OptionsPattern[]] :=
	With[{
			diameter = cellularAutomatonDiameter[r],
			sweeps = history[[;; ;; Length[First[history]]]]},
		If[OptionValue["InfiniteSteps"],
			ResourceFunction["ArraySkew"][
				sweeps[[All, diameter ;;]],
				Ceiling[r]],
			MapIndexed[
				#1[[;; -((diameter - 1) (First[#2] - 1) + 1)]] &,
				sweeps[[1 ;; 
					UpTo[
						Quotient[
								Length@First[history] - 1, 
								diameter - 1] + 
							1]]]]]]


End[];


EndPackage[];
