import Proofs.QuicShellClockARM64Finish

import Proofs.QuicShellClockFlow

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellClock (Bytes)
open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

def failurePC : OS → Nat
  | .linux => 184
  | .macos => 108
  | .windows => 120

def loopPC : OS → Nat
  | .linux => 124
  | .macos => 88
  | .windows => 92

def completePC : OS → Nat
  | .linux => 176
  | .macos => 104
  | .windows => 116

def firstPC : OS → Nat
  | .linux => 56
  | .macos => 48
  | .windows => 44

def secondPC : OS → Nat
  | .linux => 112
  | .macos => 72
  | .windows => 52

structure Active (os : OS) (p : Key) (s t : State) : Prop extends Stable os p s t where
  arg : reg t 19 = p.arg
  error : os ≠ .linux → reg t 20 = 9

structure Failed (os : OS) (p : Key) (s t : State) : Prop extends Active os p s t where
  pc : t.pc = plus p.entry (failurePC os)

structure Filling (os : OS) (p : Key) (s : State) (now unix : Word) (xs : Bytes)
    (t : State) : Prop extends Active os p s t where
  pc : t.pc = plus p.entry (if os ≠ .linux ∧ xs.length = 32 then completePC os else loopPC os)
  index : os = .linux → reg t 20 = BitVec.ofNat 64 xs.length
  nowWord : t.mem.read64 p.arg = now
  unixWord : t.mem.read64 (p.arg+8) = unix
  data : ∀ i (hi : i < xs.length), t.mem.read8 (plus p.arg (16+i)) = xs[i]

theorem fail_linux {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Failed .linux p s u) :
    Executes (engine .linux p) p.ret u [] (Clock.failPath .linuxArm p)
      (Clock.Exit (model .linux) p s none) := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 184 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 9 0) = ⟨plus p.entry 184,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800120 u
  have next0 : t1.pc = plus p.entry 188 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxArm p 184 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨46,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 9 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800120_eq _ u]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable next0
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq; cases eq

theorem ok_linux {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (now unix : Word) (xs : Bytes) (h : Filling .linux p s now unix xs u) (size : xs.length = 32) :
    Executes (engine .linux p) p.ret u [] (Clock.okPath .linuxArm p)
      (Clock.Exit (model .linux) p s (some ⟨now,unix,xs⟩)) := by
  have g := e.geometry
  have initPC : u.pc = plus p.entry 124 := by
    have pos := h.pc
    simp only [size,ne_eq,not_true_eq_false,not_false_eq_true,and_true,reduceCtorEq,
      ↓reduceIte,completePC,loopPC] at pos
    exact pos
  have index : reg u 20 = 32 := by rw [h.index rfl,size];rfl
  have pc0 : u.pc = plus p.entry 124 := initPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 20) 32 false) = ⟨plus p.entry 124,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100829f u
  have next0 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 128 := next0
  have ev1 : observe t1 (.bCond .CS 48) = ⟨plus p.entry 128,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .CS t1.pstate) = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~32#64) true).2 = true
    rw [index];rfl
  let t2 : State := {t1 with pc := plus p.entry 176}
  have take1 : op54000182 t1 = t2 := by
    unfold op54000182
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 176 := rfl
  have pc2 : t2.pc = plus p.entry 176 := next1
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 176,4,[]⟩ := by simp only [observe,pc2]
  let t3 := opd2800000 t2
  have next2 : t3.pc = plus p.entry 180 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.pc = plus p.entry 180 := next2
  have ev3 : observe t3 (.b 8) = ⟨plus p.entry 180,4,[]⟩ := by simp only [observe,pc3]
  let t4 := op14000002 t3
  have next3 : t4.pc = plus p.entry 188 := by
    change t3.pc+8 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxArm p 124 4 .none,cpu .clock .linuxArm p 128 4 .none,cpu .clock .linuxArm p 176 4 .none,cpu .clock .linuxArm p 180 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 20) 32 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100829f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨32,by decide⟩
      (.bCond .CS 48) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op54000182_eq _ t1,take1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨44,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800000_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨45,by decide⟩
      (.b 8) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op14000002_eq _ t3]
    exact .nil _
  have stable : Stable .linux p s t4 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable next3
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq
    cases eq
    have value : v.mem = u.mem := mem
    refine ⟨?_,?_,size,?_⟩
    · exact congrArg some ((congrArg (fun z : Memory => z.read64 p.arg) value).trans h.nowWord)
    · exact congrArg some ((congrArg (fun z : Memory => z.read64 (p.arg+8)) value).trans h.unixWord)
    · intro i hi
      exact congrArg some ((congrArg (fun z : Memory => z.read8 (plus p.arg (16+i))) value).trans (h.data i hi))

theorem fail_macos {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Failed .macos p s u) :
    Executes (engine .macos p) p.ret u [] (Clock.failPath .macosArm p)
      (Clock.Exit (model .macos) p s none) := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 108 := h.pc
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 108,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opaa1403e0 u
  have next0 : t1.pc = plus p.entry 112 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u
      [cpu .clock .macosArm p 108 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨27,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403e0_eq _ u]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable next0
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans (h.error (by decide)))
  · intro tick eq; cases eq

theorem ok_macos {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (now unix : Word) (xs : Bytes) (h : Filling .macos p s now unix xs u) (size : xs.length = 32) :
    Executes (engine .macos p) p.ret u [] (Clock.okPath .macosArm p)
      (Clock.Exit (model .macos) p s (some ⟨now,unix,xs⟩)) := by
  have g := e.geometry
  have initPC : u.pc = plus p.entry 104 := by
    have pos := h.pc
    simp only [size,ne_eq,not_true_eq_false,not_false_eq_true,and_true,reduceCtorEq,
      ↓reduceIte,completePC,loopPC] at pos
    exact pos
  have pc0 : u.pc = plus p.entry 104 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 20) 0 0) = ⟨plus p.entry 104,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800014 u
  have next0 : t1.pc = plus p.entry 108 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 108 := next0
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 108,4,[]⟩ := by simp only [observe,pc1]
  let t2 := opaa1403e0 t1
  have next1 : t2.pc = plus p.entry 112 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u
      [cpu .clock .macosArm p 104 4 .none,cpu .clock .macosArm p 108 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨26,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 20) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800014_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨27,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1403e0_eq _ t1]
    exact .nil _
  have stable : Stable .macos p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable next1
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq
    cases eq
    have value : v.mem = u.mem := mem
    refine ⟨?_,?_,size,?_⟩
    · exact congrArg some ((congrArg (fun z : Memory => z.read64 p.arg) value).trans h.nowWord)
    · exact congrArg some ((congrArg (fun z : Memory => z.read64 (p.arg+8)) value).trans h.unixWord)
    · intro i hi
      exact congrArg some ((congrArg (fun z : Memory => z.read8 (plus p.arg (16+i))) value).trans (h.data i hi))

theorem fail_windows {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Failed .windows p s u) :
    Executes (engine .windows p) p.ret u [] (Clock.failPath .windowsArm p)
      (Clock.Exit (model .windows) p s none) := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 120 := h.pc
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 120,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opaa1403e0 u
  have next0 : t1.pc = plus p.entry 124 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u
      [cpu .clock .windowsArm p 120 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨30,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403e0_eq _ u]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable next0
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans (h.error (by decide)))
  · intro tick eq; cases eq

theorem ok_windows {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (now unix : Word) (xs : Bytes) (h : Filling .windows p s now unix xs u) (size : xs.length = 32) :
    Executes (engine .windows p) p.ret u [] (Clock.okPath .windowsArm p)
      (Clock.Exit (model .windows) p s (some ⟨now,unix,xs⟩)) := by
  have g := e.geometry
  have initPC : u.pc = plus p.entry 116 := by
    have pos := h.pc
    simp only [size,ne_eq,not_true_eq_false,not_false_eq_true,and_true,reduceCtorEq,
      ↓reduceIte,completePC,loopPC] at pos
    exact pos
  have pc0 : u.pc = plus p.entry 116 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 20) 0 0) = ⟨plus p.entry 116,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800014 u
  have next0 : t1.pc = plus p.entry 120 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 120 := next0
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 120,4,[]⟩ := by simp only [observe,pc1]
  let t2 := opaa1403e0 t1
  have next1 : t2.pc = plus p.entry 124 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u
      [cpu .clock .windowsArm p 116 4 .none,cpu .clock .windowsArm p 120 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨29,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 20) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800014_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨30,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1403e0_eq _ t1]
    exact .nil _
  have stable : Stable .windows p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable next1
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq
    cases eq
    have value : v.mem = u.mem := mem
    refine ⟨?_,?_,size,?_⟩
    · exact congrArg some ((congrArg (fun z : Memory => z.read64 p.arg) value).trans h.nowWord)
    · exact congrArg some ((congrArg (fun z : Memory => z.read64 (p.arg+8)) value).trans h.unixWord)
    · intro i hi
      exact congrArg some ((congrArg (fun z : Memory => z.read8 (plus p.arg (16+i))) value).trans (h.data i hi))


end Quic.ShellTime.ARM64
