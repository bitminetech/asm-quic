import Proofs.QuicShellClockX86Finish

import Proofs.QuicShellClockFlow

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellClock (Bytes)
open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

def failurePC : OS → Nat
  | .linux => 150
  | .macos => 99
  | .windows => 101

def loopPC : OS → Nat
  | .linux => 105
  | .macos => 74
  | .windows => 67

def completePC : OS → Nat
  | .linux => 143
  | .macos => 92
  | .windows => 94

def firstPC : OS → Nat
  | .linux => 41
  | .macos => 32
  | .windows => 25

def secondPC : OS → Nat
  | .linux => 95
  | .macos => 60
  | .windows => 35

structure Active (os : OS) (p : Key) (s t : Cpu) : Prop extends Stable os p s t where
  arg : t.regs.rbx = p.arg
  error : os ≠ .linux → True

structure Failed (os : OS) (p : Key) (s t : Cpu) : Prop extends Active os p s t where
  pc : t.rip = plus p.entry (failurePC os)

structure Filling (os : OS) (p : Key) (s : Cpu) (now unix : Word) (xs : Bytes)
    (t : Cpu) : Prop extends Active os p s t where
  pc : t.rip = plus p.entry (if os ≠ .linux ∧ xs.length = 32 then completePC os else loopPC os)
  index : os = .linux → t.regs.rbp = BitVec.ofNat 64 xs.length
  nowWord : t.mem.readSize .q p.arg = now
  unixWord : t.mem.readSize .q (p.arg+8) = unix
  data : ∀ i (hi : i < xs.length), t.mem.read (plus p.arg (16+i)) = xs[i]

theorem fail_linux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (h : Failed .linux p s u) :
    Executes (engine .linux p) p.ret u [] (Clock.failPath .linuxX86 p)
      (Clock.Exit (model .linux) p s none) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 150 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 9), 5⟩ = ⟨plus p.entry 150,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opb809000000 u
  have next0 : t1.rip = plus p.entry 155 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxX86 p 150 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 150 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 9), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb809000000_eq u h.live]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable next0
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq; cases eq

theorem ok_linux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (now unix : Word) (xs : Bytes) (h : Filling .linux p s now unix xs u) (size : xs.length = 32) :
    Executes (engine .linux p) p.ret u [] (Clock.okPath .linuxX86 p)
      (Clock.Exit (model .linux) p s (some ⟨now,unix,xs⟩)) := by
  have g := e.geometry
  have initPC : u.rip = plus p.entry 105 := by
    have pos := h.pc
    simp only [size,ne_eq,not_true_eq_false,not_false_eq_true,and_true,reduceCtorEq,
      ↓reduceIte,completePC,loopPC] at pos
    exact pos
  have index : u.regs.rbp = 32 := by rw [h.index rfl,size];rfl
  have pc0 : u.rip = plus p.entry 105 := initPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.imm 32), 4⟩ = ⟨plus p.entry 105,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op4883fd20 u
  have next0 : t1.rip = plus p.entry 109 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 109 := next0
  have ev1 : observe t1 ⟨.jcc .ae 32, 2⟩ = ⟨plus p.entry 109,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ae.eval t1.flags) = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.rbp 32 u.flags) = true
    rw [index];rfl
  let t2 : Cpu := {t1 with rip := plus p.entry 143}
  have take1 : op7320 t1 = t2 := by
    unfold op7320
    rw [test1,pc1]
    have valid : canonical (plus p.entry 143) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 143) (w := 1)
        (by change _ ≤ (image .clock .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 109+2+32 = plus p.entry 143 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 143 := rfl
  have pc2 : t2.rip = plus p.entry 143 := next1
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 143,5,[]⟩ := by simp only [observe,pc2]
  let t3 := opb800000000 t2
  have next2 : t3.rip = plus p.entry 148 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 148 := next2
  have ev3 : observe t3 ⟨.jmp (.rel 5), 2⟩ = ⟨plus p.entry 148,2,[]⟩ := by simp only [observe,pc3]
  let t4 := opeb05 t3
  have valid3 : canonical (t3.rip+2+(5)) = true := by
    rw [pc3]
    rw [show plus p.entry 148+2+(5) = plus p.entry 155 by simp [plus,BitVec.add_assoc]]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 155) (w := 1)
      (by change _ ≤ (image .clock .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have next3 : t4.rip = plus p.entry 155 := by
    change t3.rip+2+(5) = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxX86 p 105 4 .none,cpu .clock .linuxX86 p 109 2 .none,cpu .clock .linuxX86 p 143 5 .none,cpu .clock .linuxX86 p 148 2 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 105 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.imm 32), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4883fd20_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 109 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 32, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7320_eq t1 h.live,take1]
    refine congrStep (bodyStep (t := t2) e h.broad 143 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb800000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 148 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel 5), 2⟩ (by rfl) pc3 h.live ?_) ev3
    rw [opeb05_eq t3 h.live valid3]
    exact .nil _
  have stable : Stable .linux p s t4 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable next3
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq
    cases eq
    have value : v.mem = u.mem := mem
    refine ⟨?_,?_,size,?_⟩
    · exact congrArg some ((congrArg (fun z : Mem => z.readSize .q p.arg) value).trans h.nowWord)
    · exact congrArg some ((congrArg (fun z : Mem => z.readSize .q (p.arg+8)) value).trans h.unixWord)
    · intro i hi
      exact congrArg some ((congrArg (fun z : Mem => z.read (plus p.arg (16+i))) value).trans (h.data i hi))

theorem fail_macos {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Failed .macos p s u) :
    Executes (engine .macos p) p.ret u [] (Clock.failPath .macosX86 p)
      (Clock.Exit (model .macos) p s none) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 99 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 9), 5⟩ = ⟨plus p.entry 99,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opb809000000 u
  have next0 : t1.rip = plus p.entry 104 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u
      [cpu .clock .macosX86 p 99 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 99 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 9), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb809000000_eq u h.live]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable next0
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq; cases eq

theorem ok_macos {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (now unix : Word) (xs : Bytes) (h : Filling .macos p s now unix xs u) (size : xs.length = 32) :
    Executes (engine .macos p) p.ret u [] (Clock.okPath .macosX86 p)
      (Clock.Exit (model .macos) p s (some ⟨now,unix,xs⟩)) := by
  have g := e.geometry
  have initPC : u.rip = plus p.entry 92 := by
    have pos := h.pc
    simp only [size,ne_eq,not_true_eq_false,not_false_eq_true,and_true,reduceCtorEq,
      ↓reduceIte,completePC,loopPC] at pos
    exact pos
  have pc0 : u.rip = plus p.entry 92 := initPC
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 92,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opb800000000 u
  have next0 : t1.rip = plus p.entry 97 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 97 := next0
  have ev1 : observe t1 ⟨.jmp (.rel 5), 2⟩ = ⟨plus p.entry 97,2,[]⟩ := by simp only [observe,pc1]
  let t2 := opeb05 t1
  have valid1 : canonical (t1.rip+2+(5)) = true := by
    rw [pc1]
    rw [show plus p.entry 97+2+(5) = plus p.entry 104 by simp [plus,BitVec.add_assoc]]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 104) (w := 1)
      (by change _ ≤ (image .clock .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have next1 : t2.rip = plus p.entry 104 := by
    change t1.rip+2+(5) = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u
      [cpu .clock .macosX86 p 92 5 .none,cpu .clock .macosX86 p 97 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 92 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 97 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel 5), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opeb05_eq t1 h.live valid1]
    exact .nil _
  have stable : Stable .macos p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable next1
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq
    cases eq
    have value : v.mem = u.mem := mem
    refine ⟨?_,?_,size,?_⟩
    · exact congrArg some ((congrArg (fun z : Mem => z.readSize .q p.arg) value).trans h.nowWord)
    · exact congrArg some ((congrArg (fun z : Mem => z.readSize .q (p.arg+8)) value).trans h.unixWord)
    · intro i hi
      exact congrArg some ((congrArg (fun z : Mem => z.read (plus p.arg (16+i))) value).trans (h.data i hi))

theorem fail_windows {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Failed .windows p s u) :
    Executes (engine .windows p) p.ret u [] (Clock.failPath .windowsX86 p)
      (Clock.Exit (model .windows) p s none) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 101 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 9), 5⟩ = ⟨plus p.entry 101,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opb809000000 u
  have next0 : t1.rip = plus p.entry 106 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u
      [cpu .clock .windowsX86 p 101 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 101 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 9), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb809000000_eq u h.live]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable next0
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq; cases eq

theorem ok_windows {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (now unix : Word) (xs : Bytes) (h : Filling .windows p s now unix xs u) (size : xs.length = 32) :
    Executes (engine .windows p) p.ret u [] (Clock.okPath .windowsX86 p)
      (Clock.Exit (model .windows) p s (some ⟨now,unix,xs⟩)) := by
  have g := e.geometry
  have initPC : u.rip = plus p.entry 94 := by
    have pos := h.pc
    simp only [size,ne_eq,not_true_eq_false,not_false_eq_true,and_true,reduceCtorEq,
      ↓reduceIte,completePC,loopPC] at pos
    exact pos
  have pc0 : u.rip = plus p.entry 94 := initPC
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 94,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opb800000000 u
  have next0 : t1.rip = plus p.entry 99 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 99 := next0
  have ev1 : observe t1 ⟨.jmp (.rel 5), 2⟩ = ⟨plus p.entry 99,2,[]⟩ := by simp only [observe,pc1]
  let t2 := opeb05 t1
  have valid1 : canonical (t1.rip+2+(5)) = true := by
    rw [pc1]
    rw [show plus p.entry 99+2+(5) = plus p.entry 106 by simp [plus,BitVec.add_assoc]]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 106) (w := 1)
      (by change _ ≤ (image .clock .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have next1 : t2.rip = plus p.entry 106 := by
    change t1.rip+2+(5) = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u
      [cpu .clock .windowsX86 p 94 5 .none,cpu .clock .windowsX86 p 99 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 94 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 99 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel 5), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opeb05_eq t1 h.live valid1]
    exact .nil _
  have stable : Stable .windows p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable next1
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  · exact congrArg some (status.trans rfl)
  · intro tick eq
    cases eq
    have value : v.mem = u.mem := mem
    refine ⟨?_,?_,size,?_⟩
    · exact congrArg some ((congrArg (fun z : Mem => z.readSize .q p.arg) value).trans h.nowWord)
    · exact congrArg some ((congrArg (fun z : Mem => z.readSize .q (p.arg+8)) value).trans h.unixWord)
    · intro i hi
      exact congrArg some ((congrArg (fun z : Mem => z.read (plus p.arg (16+i))) value).trans (h.data i hi))


end Quic.ShellTime.X86_64
