(* Tests for compiling cellular automata to oblivious ring machines and to cyclic tag systems. *)

VerificationTest[
	Needs["EricJamesParfitt`CyclicTagCompiler`"],
	Null,
	TestID -> "CellularAutomaton-Load"
]

(* Cyclic tag systems are run with the paclet's own CyclicTagSystem. The other reference systems are resource
   functions; the paclet's resolver also finds those that are not yet in the Wolfram Function Repository. *)
ctEvolve = CyclicTagSystem;
ormEvolve = EricJamesParfitt`CyclicTagCompiler`Private`resourceFunction["ObliviousRingMachine"];

(* If a reference system could not be loaded, for example without a network connection, the other tests fail. *)
VerificationTest[
	MatchQ[{ormEvolve}, {__ResourceFunction}],
	True,
	TestID -> "CellularAutomaton-ReferenceSystems"
]

(* Without "InfiniteSteps" the compiled system reproduces the cells whose light cones stay inside the tape:
   2 r fewer cells each step, shifted by Ceiling[r] cells, for as long as some cells are left. *)
reliableRegion[{n_, k_, r_}, init_, t_] :=
	With[{tapeLength = Length[init]},
		MapIndexed[
			Take[#1[[Ceiling[r] (First[#2] - 1) + 1 ;;]], tapeLength - 2 r (First[#2] - 1)] &,
			Take[CellularAutomaton[{n, k, r}, init, t], UpTo[Quotient[tapeLength - 1, 2 r] + 1]]]]

caViaObliviousRingMachine[{n_, k_, r_}, init_, t_, opts___] :=
	DecodeObliviousRingMachineToCellularAutomaton[
		ormEvolve[
			CellularAutomatonToObliviousRingMachineRule[{n, k, r}, Length[init], k, opts],
			CellularAutomatonToObliviousRingMachineInit[init, r, k, opts],
			CellularAutomatonToObliviousRingMachineSteps[t, Length[init], r, k, opts]],
		r,
		k,
		"TapeLength" -> Length[init],
		opts]

caViaCyclicTag[{n_, k_, r_}, init_, t_, opts___] :=
	DecodeCyclicTagToCellularAutomaton[
		ctEvolve[
			CellularAutomatonToCyclicTagRule[{n, k, r}, Length[init], k, opts],
			CellularAutomatonToCyclicTagInit[init, k, r, opts],
			CellularAutomatonToCyclicTagSteps[t, Length[init], k, r, opts]],
		Length[init],
		k,
		r,
		opts]

(* Rules with 2 and 3 colors and ranges 1/2, 1, 3/2 and 2, with a few initial conditions each. *)
caCases =
	BlockRandom[
		Catenate@Table[
			Table[{spec, RandomInteger[spec[[2]] - 1, RandomInteger[{3, 6}]], RandomInteger[{0, 3}]}, 4],
			{spec, {{30, 2, 1}, {110, 2, 1}, {RandomInteger[3^27 - 1], 3, 1}, {6, 2, 1/2},
				{RandomInteger[2^16 - 1], 2, 3/2}, {RandomInteger[2^32 - 1], 2, 2}}}],
		RandomSeeding -> 8];


(* Oblivious ring machine stage *)

VerificationTest[
	CellularAutomatonToObliviousRingMachineRule[30],
	{{{1, 1, 1} -> {0, 1, 1}, {1, 1, 0} -> {0, 1, 0}, {1, 0, 1} -> {0, 0, 1}, {1, 0, 0} -> {1, 0, 0},
		{0, 1, 1} -> {1, 1, 1}, {0, 1, 0} -> {1, 1, 0}, {0, 0, 1} -> {1, 0, 1}, {0, 0, 0} -> {0, 0, 0}}},
	TestID -> "CellularAutomaton-ORM-Rule"
]

(* A sweep is the steps that refresh the 2 r copies and the steps that rewrite the tape. With
   "Optimization" -> "MultiCells" each half rewrites several cells per step, so a sweep is shorter than 2 r + tapeLength. *)
VerificationTest[
	Length[CellularAutomatonToObliviousRingMachineRule[30, 4, "InfiniteSteps" -> True]],
	3,
	TestID -> "CellularAutomaton-ORM-RuleInfiniteSteps"
]

VerificationTest[
	Length[CellularAutomatonToObliviousRingMachineRule[30, 4, "InfiniteSteps" -> True, "Optimization" -> "DeletedSymbolsHighest"]],
	6,
	TestID -> "CellularAutomaton-ORM-RuleInfiniteStepsOneCell"
]

VerificationTest[
	{
		CellularAutomatonToObliviousRingMachineInit[{1, 0, 1}],
		CellularAutomatonToObliviousRingMachineInit[{1, 0, 1}, 1, "InfiniteSteps" -> True],
		CellularAutomatonToObliviousRingMachineInit[{1, 0, 1}, 1/2, "InfiniteSteps" -> True]
	},
	{{1, 0, 1}, {0, 0, 1, 0, 1}, {0, 1, 0, 1}},
	TestID -> "CellularAutomaton-ORM-Init"
]

VerificationTest[
	{
		CellularAutomatonToObliviousRingMachineSteps[3, 5],
		CellularAutomatonToObliviousRingMachineSteps[3, 5, 1, "InfiniteSteps" -> True],
		CellularAutomatonToObliviousRingMachineSteps[3, 5, 3/2, "InfiniteSteps" -> True]
	},
	{15, 9, 15},
	TestID -> "CellularAutomaton-ORM-Steps"
]

(* One cell at a time a sweep is 2 r copies plus tapeLength cells. *)
VerificationTest[
	{
		CellularAutomatonToObliviousRingMachineSteps[3, 5, 1, "InfiniteSteps" -> True, "Optimization" -> "DeletedSymbolsHighest"],
		CellularAutomatonToObliviousRingMachineSteps[3, 5, 3/2, "InfiniteSteps" -> True, "Optimization" -> "DeletedSymbolsHighest"]
	},
	{21, 24},
	TestID -> "CellularAutomaton-ORM-StepsOneCell"
]

(* Steps has to agree with the sweep the rule actually describes, or the decoder reads the wrong rows. *)
VerificationTest[
	Table[
		CellularAutomatonToObliviousRingMachineSteps[1, tapeLength, r, k, "InfiniteSteps" -> True] ===
			Length[
				CellularAutomatonToObliviousRingMachineRule[{0, k, r}, tapeLength, k,
					"InfiniteSteps" -> True]],
		{k, {2, 3}},
		{r, {1/2, 1, 3/2, 2}},
		{tapeLength, {1, 2, 5, 8, 13}}],
	ConstantArray[True, {2, 4, 5}],
	TestID -> "CellularAutomaton-ORM-StepsMatchesRuleLength"
]

VerificationTest[
	caViaObliviousRingMachine[{30, 2, 1}, {0, 0, 0, 1, 0, 0, 1}, 3],
	reliableRegion[{30, 2, 1}, {0, 0, 0, 1, 0, 0, 1}, 3],
	TestID -> "CellularAutomaton-ORM-RoundTrip"
]

VerificationTest[
	caViaObliviousRingMachine[{30, 2, 1}, {0, 0, 0, 1, 0, 0, 1}, 5, "InfiniteSteps" -> True],
	CellularAutomaton[30, {0, 0, 0, 1, 0, 0, 1}, 5],
	TestID -> "CellularAutomaton-ORM-RoundTripInfiniteSteps"
]

VerificationTest[
	caViaObliviousRingMachine[{6, 2, 1/2}, {0, 1, 0, 0, 1, 1}, 4, "InfiniteSteps" -> True],
	CellularAutomaton[{6, 2, 1/2}, {0, 1, 0, 0, 1, 1}, 4],
	TestID -> "CellularAutomaton-ORM-RoundTripHalfRange"
]

(* A step that rewrites several cells reads a window of more than 2 r + 1 cells, which a short tape has
   no room for, so these are the tape lengths where the compiler has to settle for fewer cells a step. *)
VerificationTest[
	Select[
		Catenate@Table[
			{spec, Table[Mod[j^2 + j + 1, spec[[2]]], {j, tapeLength}], 3},
			{spec, {{6, 2, 1/2}, {30, 2, 1}, {45678, 2, 3/2}, {3141592653, 2, 2},
				{2007, 3, 1/2}, {2615061, 3, 1}}},
			{tapeLength, Range[2, 7]}],
		caViaObliviousRingMachine @@ # =!= reliableRegion @@ # &],
	{},
	TestID -> "CellularAutomaton-ORM-RoundTripShortTapes"
]


(* Cyclic tag *)

VerificationTest[
	Select[caCases, caViaCyclicTag @@ # =!= reliableRegion @@ # &],
	{},
	TestID -> "CellularAutomaton-CyclicTag-Default"
]

VerificationTest[
	Select[caCases, caViaCyclicTag[Sequence @@ #, "InfiniteSteps" -> True] =!= CellularAutomaton @@ # &],
	{},
	TestID -> "CellularAutomaton-CyclicTag-InfiniteSteps"
]

VerificationTest[
	Select[caCases[[;; ;; 4]], caViaCyclicTag[Sequence @@ #, "TargetSystem" -> "Rule110"] =!= reliableRegion @@ # &],
	{},
	TestID -> "CellularAutomaton-CyclicTag-Rule110"
]

VerificationTest[
	SameQ[
		CellularAutomatonToCyclicTagRule[30, 6],
		CellularAutomatonToCyclicTagRule[{30}, 6],
		CellularAutomatonToCyclicTagRule[{30, 2}, 6],
		CellularAutomatonToCyclicTagRule[{30, 2, 1}, 6],
		CellularAutomatonToCyclicTagRule[Thread[Tuples[{1, 0}, 3] -> IntegerDigits[30, 2, 8]], 6]],
	True,
	TestID -> "CellularAutomaton-CyclicTag-RuleForms"
]

VerificationTest[
	Divisible[Length[CellularAutomatonToCyclicTagRule[30, 4, "TargetSystem" -> "Rule110"]], 6],
	True,
	TestID -> "CellularAutomaton-CyclicTag-Rule110MultipleOf6"
]


(* Compiled cellular automata *)

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[30, 8][{0, 0, 0, 1, 0, 0, 1, 0}, 4],
	reliableRegion[{30, 2, 1}, {0, 0, 0, 1, 0, 0, 1, 0}, 4],
	TestID -> "CellularAutomaton-Compiled-Default"
]

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[30, 8, "InfiniteSteps" -> True][{0, 0, 0, 1, 0, 0, 1, 0}, 3],
	CellularAutomaton[30, {0, 0, 0, 1, 0, 0, 1, 0}, 3],
	TestID -> "CellularAutomaton-Compiled-InfiniteSteps"
]

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[30, 6, "Mod6CyclicTag" -> True][{0, 0, 0, 1, 0, 0}, 2],
	reliableRegion[{30, 2, 1}, {0, 0, 0, 1, 0, 0}, 2],
	TestID -> "CellularAutomaton-Compiled-Mod6CyclicTag"
]

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[{2007, 3, 1}, 5][{0, 1, 2, 0, 1}, 2],
	reliableRegion[{2007, 3, 1}, {0, 1, 2, 0, 1}, 2],
	TestID -> "CellularAutomaton-Compiled-ThreeColors"
]

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[Thread[Tuples[{1, 0}, 3] -> IntegerDigits[110, 2, 8]], 6, "InfiniteSteps" -> True][
		{0, 1, 0, 0, 1, 1}, 3],
	CellularAutomaton[110, {0, 1, 0, 0, 1, 1}, 3],
	TestID -> "CellularAutomaton-Compiled-ExplicitRules"
]

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[{6, 2, 1/2}, 5, "InfiniteSteps" -> True][{0, 1, 0, 0, 1}, 4],
	CellularAutomaton[{6, 2, 1/2}, {0, 1, 0, 0, 1}, 4],
	TestID -> "CellularAutomaton-Compiled-HalfRange"
]

VerificationTest[
	Length /@ CompiledCellularAutomatonToCyclicTag[30, 7][{0, 0, 0, 1, 0, 0, 0}, 5],
	{7, 5, 3, 1},
	TestID -> "CellularAutomaton-Compiled-ShrinkingRegion"
]

VerificationTest[
	CompiledCellularAutomatonToCyclicTag[30, 6, "InfiniteSteps" -> True][{0, 0, 1, 0, 0, 1}, 3],
	caViaCyclicTag[{30, 2, 1}, {0, 0, 1, 0, 0, 1}, 3, "InfiniteSteps" -> True],
	TestID -> "CellularAutomaton-Compiled-SameAsStages"
]

(* Init uses enough colors for the colors in init, even when k is smaller. *)
VerificationTest[
	{
		CellularAutomatonToCyclicTagInit[{0, 2, 1, 0}] === CellularAutomatonToCyclicTagInit[{0, 2, 1, 0}, 3],
		DecodeCyclicTagToCellularAutomaton[
			CyclicTagSystem[
				CellularAutomatonToCyclicTagRule[{2007, 3, 1}, 7, "InfiniteSteps" -> True],
				CellularAutomatonToCyclicTagInit[{0, 2, 1, 0, 1, 2, 0}, 2, 1, "InfiniteSteps" -> True],
				CellularAutomatonToCyclicTagSteps[4, 7, 3, 1, "InfiniteSteps" -> True]],
			7, 3, 1, "InfiniteSteps" -> True] === CellularAutomaton[{2007, 3, 1}, {0, 2, 1, 0, 1, 2, 0}, 4]
	},
	{True, True},
	TestID -> "CellularAutomaton-Init-ColorsFromInit"
]


(* The "Optimization" option *)

VerificationTest[
	OptionValue[CellularAutomatonToObliviousRingMachineRule, "Optimization"],
	"MultiCells",
	TestID -> "CellularAutomaton-Optimization-Default"
]

(* A setting that is not a boolean is not implemented, so nothing evaluates. *)
VerificationTest[
	MatchQ[
		{
			CellularAutomatonToObliviousRingMachineRule[30, 5, 2, "Optimization" -> "None"],
			CellularAutomatonToObliviousRingMachineInit[{1, 0, 1}, 1, "Optimization" -> "None"],
			DecodeObliviousRingMachineToCellularAutomaton[{{0, 1, 1}}, 1, 2, "Optimization" -> "None"]
		},
		{
			_CellularAutomatonToObliviousRingMachineRule,
			_CellularAutomatonToObliviousRingMachineInit,
			_DecodeObliviousRingMachineToCellularAutomaton
		}],
	True,
	TestID -> "CellularAutomaton-Optimization-UnimplementedSettingDoesNotEvaluate"
]

(* With "InfiniteSteps" -> True the option only changes how a sweep is cut up, never the initial
   condition or the row it decodes to. Without it the tape is padded, which the tests below cover. *)
VerificationTest[
	Table[
		CellularAutomatonToObliviousRingMachineInit[init, r, "InfiniteSteps" -> True] ===
			CellularAutomatonToObliviousRingMachineInit[init, r,
				"InfiniteSteps" -> True, "Optimization" -> "DeletedSymbolsHighest"],
		{init, {{}, {1}, {0, 1, 1, 0, 1}}},
		{r, {1/2, 1, 3/2, 2}}],
	ConstantArray[True, {3, 4}],
	TestID -> "CellularAutomaton-Optimization-InitUnchanged"
]

(* Rewriting several cells at a time compiles to a smaller cyclic tag system. *)
VerificationTest[
	With[{
			multi = Length[CellularAutomatonToCyclicTagRule[30, 10, 2, "InfiniteSteps" -> True]],
			single =
				Length[
					CellularAutomatonToCyclicTagRule[30, 10, 2,
						"InfiniteSteps" -> True, "Optimization" -> "DeletedSymbolsHighest"]]},
		multi < single],
	True,
	TestID -> "CellularAutomaton-Optimization-Smaller"
]


(* One option covers both stages of the chain, so it is one entry asking for both their optimizations. *)
VerificationTest[
	Sort[OptionValue[CellularAutomatonToCyclicTagRule, "Optimization"]],
	{"DeletedSymbolsHighest", "MultiCells"},
	TestID -> "CellularAutomaton-Optimization-ChainAsksForBoth"
]

(* All asks for every optimization, and is the same as letting each stage use its own default. *)
VerificationTest[
	CellularAutomatonToCyclicTagRule[30, 6, 2, "InfiniteSteps" -> True, "Optimization" -> All] ===
		CellularAutomatonToCyclicTagRule[30, 6, 2, "InfiniteSteps" -> True],
	True,
	TestID -> "CellularAutomaton-Optimization-All"
]

(* Naming only the other stage's optimization leaves this stage unoptimized rather than refusing. *)
VerificationTest[
	CellularAutomatonToObliviousRingMachineRule[30, 4, 2,
			"InfiniteSteps" -> True, "Optimization" -> "DeletedSymbolsHighest"] ===
		CellularAutomatonToObliviousRingMachineRule[30, 4, 2,
			"InfiniteSteps" -> True, "Optimization" -> None],
	True,
	TestID -> "CellularAutomaton-Optimization-OtherStageOnly"
]

(* Without "InfiniteSteps" the rule is one step that the ring machine repeats, and it stays one step
   however long the tape is. A rule that short is the point of compiling this way, so the tape is padded
   up to a multiple of the block size instead of the rule spelling a whole sweep out. *)
VerificationTest[
	Union@Flatten@Table[
		Length[CellularAutomatonToObliviousRingMachineRule[{0, k, r}, tapeLength, k]],
		{k, {2, 3}},
		{r, {1/2, 1, 3/2, 2}},
		{tapeLength, {1, 5, 13, 32}}],
	{1},
	TestID -> "CellularAutomaton-Optimization-FiniteStepsRuleIsOneStep"
]

(* The padding goes behind the initial condition, among the cells the decoder drops anyway. *)
VerificationTest[
	{
		CellularAutomatonToObliviousRingMachineInit[{0, 1, 1, 0, 1, 1, 0}, 1],
		CellularAutomatonToObliviousRingMachineInit[{0, 1, 1, 0, 1, 1, 0}, 1, 2, "Optimization" -> None]
	},
	{{0, 1, 1, 0, 1, 1, 0, 0}, {0, 1, 1, 0, 1, 1, 0}},
	TestID -> "CellularAutomaton-Optimization-FiniteStepsPadsBehindInit"
]

(* The offsets of one sweep have to add up to the length of the tape, or the sweep does not come back to
   where it started and the decoder reads rows that are part one step and part the next. The padding is
   there to make them add up when the block size does not divide the tape length. *)
ormStepOffset[{_, offset_Integer}] := offset

ormStepOffset[_] = 1;

VerificationTest[
	Union@Flatten@Table[
		With[{
				rule =
					CellularAutomatonToObliviousRingMachineRule[{0, k, r}, tapeLength, k,
						"InfiniteSteps" -> infiniteSteps],
				init = ConstantArray[0, tapeLength]},
			CellularAutomatonToObliviousRingMachineSteps[1, tapeLength, r, k,
							"InfiniteSteps" -> infiniteSteps] / Length[rule] *
						Total[ormStepOffset /@ rule] ===
				Length[
					CellularAutomatonToObliviousRingMachineInit[init, r, k,
						"InfiniteSteps" -> infiniteSteps]]],
		{infiniteSteps, {False, True}},
		{k, {2, 3}},
		{r, {1/2, 1, 3/2, 2}},
		{tapeLength, {1, 2, 3, 5, 8, 13}}],
	{True},
	TestID -> "CellularAutomaton-Optimization-SweepOffsetsCoverTape"
]

(* Padding the tape costs no rows and changes nothing the decoder gives back: a cell is dropped once its
   light cone reaches the end of the tape, which happens before the padding can reach it. *)
VerificationTest[
	Table[
		caViaObliviousRingMachine[{30, 2, 1}, ConstantArray[1, tapeLength], 4] ===
			caViaObliviousRingMachine[{30, 2, 1}, ConstantArray[1, tapeLength], 4,
				"Optimization" -> "DeletedSymbolsHighest"],
		{tapeLength, {5, 7, 9, 11, 13}}],
	{True, True, True, True, True},
	TestID -> "CellularAutomaton-Optimization-FiniteStepsSameRows"
]

(* "TapeLength" is how the decoder is told how much of the ring machine tape is padding. Automatic,
   the default, means none of it is. *)
VerificationTest[
	{
		DecodeObliviousRingMachineToCellularAutomaton[{{1, 0, 1, 1, 0, 0, 1, 0}}, 1, 2, "TapeLength" -> 7],
		DecodeObliviousRingMachineToCellularAutomaton[{{1, 0, 1, 1, 0, 0, 1, 0}}, 1, 2]
	},
	{{{1, 0, 1, 1, 0, 0, 1}}, {{1, 0, 1, 1, 0, 0, 1, 0}}},
	TestID -> "CellularAutomaton-Optimization-TapeLengthDropsPadding"
]

(* Padding is cheap but not free, so a block size is only worth taking when it pays for its own padding.
   Whatever the tape length, rewriting several cells at a time is never the slower of the two. *)
VerificationTest[
	Union@Flatten@Table[
		CellularAutomatonToCyclicTagSteps[1, tapeLength, k, r] <=
			CellularAutomatonToCyclicTagSteps[1, tapeLength, k, r,
				"Optimization" -> "DeletedSymbolsHighest"],
		{k, {2, 3}},
		{r, {1/2, 1, 3/2, 2}},
		{tapeLength, {1, 2, 4, 8, 16, 32}}],
	{True},
	TestID -> "CellularAutomaton-Optimization-FiniteStepsNeverWorse"
]

(* A long tape is where it pays, and it pays by about half. *)
VerificationTest[
	{
		CellularAutomatonToCyclicTagSteps[1, 25, 2, 1],
		CellularAutomatonToCyclicTagSteps[1, 25, 2, 1, "Optimization" -> "DeletedSymbolsHighest"]
	},
	{1494, 2750},
	TestID -> "CellularAutomaton-Optimization-FiniteStepsSmaller"
]

(* The n-ary cyclic tag stage has no unoptimized version, so asking the chain for only the cellular
   automaton optimization compiles no further than that stage and gives no cyclic tag rule. *)
VerificationTest[
	MatchQ[
		CellularAutomatonToCyclicTagRule[30, 6, 2, "Optimization" -> "MultiCells"],
		{{___Integer} ...}],
	False,
	TestID -> "CellularAutomaton-Optimization-NaryStageCannotBeTurnedOff"
]
