import Proofs.QuicCrxTouchesX86Blocks
import Expected.QuicCrxTouchesX86Equal
import Std.Tactic.BVDecide
import Proofs.QuicCrxTouchesScan

namespace Quic.CrxTouches.X86_64
open X86
open Registered (Chain Obs)
open Quic.Put24.Contract (Event)
open Quic.Reference.CrxTouches (Interval result)

abbrev instAt (off : Nat) : Instr := (decode (image.drop off)).get!

def event (base : Val) (site : Nat) (data : List Event := []) : Obs :=
  ⟨⟨.fetch, addr base site, (instAt site).len⟩, data, []⟩

abbrev Traced (base : Val) := Chain (transition base)

theorem traceAt {base : Val} {s t u : Cpu} {data : List Event} {tail : List Obs}
    (site : Nat) (i : Instr) (loaded : HasImage base s.mem) (running : s.ms = none)
    (atPC : s.rip = addr base site) (bound : site < 2^64) (decoded : decode (image.drop site) = some i)
    (outcome : step i s = t) (rest : Traced base t tail u)
    (member : site ∈ sites := by decide)
    (observed : observe s i site = event base site data := by
      unfold observe event
      congr 2 <;> first | assumption | simpa [addr] | bv_omega) :
    Traced base s (event base site data :: tail) u :=
  .next ⟨site, member, i, atPC, observed.symm, running, fetchAt base s site i loaded atPC bound decoded,
    outcome.symm⟩ rest

theorem appendTrace {base : Val} {s t u : Cpu} {head tail : List Obs}
    (first : Traced base s head t) (rest : Traced base t tail u) :
    Traced base s (head ++ tail) u := by
  induction first with
  | nil => exact rest
  | next obs _ ih => exact .next obs (ih rest)

def headTrace (base received query : Val) : List Obs :=
  [event base 0 [⟨.read, received, 8⟩], event base 3 [⟨.read, query, 8⟩],
   event base 6 [⟨.read, query+8, 8⟩], event base 10, event base 14]

def checkTrace (base : Val) : List Obs := [event base 16, event base 19]

def firstTrace (base cursor : Val) : List Obs :=
  checkTrace base ++ [event base 21, event base 25, event base 28 [⟨.read, cursor, 8⟩]]

def secondTrace (base cursor : Val) : List Obs :=
  firstTrace base cursor ++ [event base 32, event base 34 [⟨.read, cursor+8, 8⟩]]

def tailTrace (base output stack : Val) : List Obs :=
  [event base 42 [⟨.write, output, 8⟩], event base 45, event base 47 [⟨.read, stack, 8⟩]]

def pairAt (m : Mem) (a : Val) : Interval := ⟨m.readSize .q a, m.readSize .q (a+8)⟩
def queryIn (s : Cpu) : Interval := ⟨s.regs.r8, s.regs.r9⟩

def Stable (s t : Cpu) : Prop :=
  t.mem = s.mem ∧ t.ms = s.ms ∧ t.regs.rdx = s.regs.rdx ∧
  t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

theorem Stable.refl (s : Cpu) : Stable s s := by
  simp [Stable]

theorem Stable.trans {s t u : Cpu} (first : Stable s t) (second : Stable t u) : Stable s u := by
  rcases first with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩
  rcases second with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,
    b7.trans a7,b8.trans a8,b9.trans a9,b10.trans a10⟩

def prologue (base : Val) (s : Cpu) : Cpu :=
  let a := move s .rcx (s.mem.readSize .q s.regs.rdi) (addr base 3)
  let b := move a .r8 (s.mem.readSize .q s.regs.rsi) (addr base 6)
  let c := move b .r9 (s.mem.readSize .q (s.regs.rsi+8)) (addr base 10)
  let d := move c .rdi (s.regs.rdi + 8) (addr base 14)
  clear d

theorem prologueRun (base : Val) (s : Cpu) (atPC : s.rip = base) (live : s.ms = none)
    (loaded : HasImage base s.mem) :
    let t := prologue base s
    Traced base s (headTrace base s.regs.rdi s.regs.rsi) t ∧ Stable s t ∧ t.rip = addr base 16 ∧
      t.regs.rdi = s.regs.rdi + 8 ∧ t.regs.rcx = s.mem.readSize .q s.regs.rdi ∧
      t.regs.rax = 0 ∧ queryIn t = pairAt s.mem s.regs.rsi := by
  let a := move s .rcx (s.mem.readSize .q s.regs.rdi) (addr base 3)
  let b := move a .r8 (s.mem.readSize .q s.regs.rsi) (addr base 6)
  let c := move b .r9 (s.mem.readSize .q (s.regs.rsi + 8)) (addr base 10)
  let d := move c .rdi (s.regs.rdi+8) (addr base 14)
  refine ⟨?_, Stable.refl s, addr_add base 14 2, rfl, rfl, rfl, rfl⟩
  · refine traceAt 0 (instAt 0) loaded live (by simpa [addr] using atPC) (by decide)
      (by decide +kernel) (t := a) ?_ ?_
    · erw [load s .rcx .rdi 0 3 live, atPC]
      simp [a, addr, Regs.get, show (↑(0:Int) : Val) = 0#64 from rfl]
    refine traceAt 3 (instAt 3) (s := a) loaded live rfl (by decide) (by decide +kernel) (t := b) ?_ ?_
    · erw [load a .r8 .rsi 0 3 live]
      simp [a, b, move, Regs.get, Regs.set, addr, BitVec.add_assoc,
        show (↑(0:Int) : Val) = 0#64 from rfl]
    refine traceAt 6 (instAt 6) (s := b) loaded live rfl (by decide) (by decide +kernel) (t := c) ?_ ?_
    · erw [load b .r9 .rsi 8 4 live]
      simp [a, b, c, move, Regs.get, Regs.set, addr, BitVec.add_assoc,
        show (↑(8:Int) : Val) = 8#64 from rfl]
    refine traceAt 10 (instAt 10) (s := c) loaded live rfl (by decide) (by decide +kernel) (t := d) ?_ ?_
    · erw [lea c .rdi .rdi 8 4 live]
      simp [a, b, c, d, move, Regs.get, Regs.set, addr, BitVec.add_assoc,
        show (↑(8:Int) : Val) = 8#64 from rfl]
    refine traceAt 14 (instAt 14) (s := d) loaded live rfl (by decide) (by decide +kernel) ?_ (.nil _)
    exact clearStatus d live

def loopCheck (s : Cpu) : Cpu := testCount s

theorem empty (base : Val) (s : Cpu) (atPC : s.rip = addr base 16)
    (live : s.ms = none) (loaded : HasImage base s.mem)
    (emptyCount : s.regs.rcx = 0) (canonicalExit : canonical (addr base 42) = true) :
    ∃ t, Traced base s (checkTrace base) t ∧ Stable s t ∧ t.rip = addr base 42 ∧ t.regs.rax = s.regs.rax := by
  let a := loopCheck s
  let t := { a with rip := addr base 42 }
  refine ⟨t, ?_, Stable.refl s, rfl, rfl⟩
  refine traceAt 16 (instAt 16) loaded live atPC (by decide) (by decide +kernel) (t := a) (test s live) ?_
  have atA : a.rip = addr base 19 := by
    change s.rip + 3#64 = _
    rw [atPC]
    exact addr_add base 16 3
  refine traceAt 19 (instAt 19) (s := a) loaded live atA (by decide) (by decide +kernel) ?_ (.nil _)
  refine jumpTaken a live .e 21 _ ?_ ?_ canonicalExit
  · rw [show Cc.eval .e a.flags = _ from testZero s, emptyCount]
    decide
  · rw [atA]
    simp [addr, BitVec.add_assoc]

def compareStart (base : Val) (s : Cpu) : Cpu :=
  let a := { loopCheck s with rip := addr base 21 }
  let b := move a .rdi (s.regs.rdi + 16) (addr base 25)
  let c := move (flagsAt b (Flags.dec .q s.regs.rcx b.flags) (addr base 28))
    .rcx (s.regs.rcx-1) (addr base 28)
  flagsAt c (Flags.sub .q s.regs.r9 (pairAt s.mem s.regs.rdi).start c.flags) (addr base 32)

def comparedStop (base : Val) (s : Cpu) : Cpu :=
  let a := { compareStart base s with rip := addr base 34 }
  flagsAt a (Flags.sub .q s.regs.r8 (pairAt s.mem s.regs.rdi).stop a.flags) (addr base 38)

theorem compareStartRun (base : Val) (s : Cpu) (atPC : s.rip = addr base 16)
    (live : s.ms = none) (loaded : HasImage base s.mem) (nonempty : s.regs.rcx ≠ 0) :
    Traced base s (firstTrace base s.regs.rdi) (compareStart base s) := by
  let a := loopCheck s
  let b := { a with rip := addr base 21 }
  let c := move b .rdi (s.regs.rdi+16) (addr base 25)
  let d := move (flagsAt c (Flags.dec .q s.regs.rcx c.flags) (addr base 28))
    .rcx (s.regs.rcx-1) (addr base 28)
  refine traceAt 16 (instAt 16) loaded live atPC (by decide) (by decide +kernel) (t := a) (test s live) ?_
  have atA : a.rip = addr base 19 := by
    change s.rip + 3#64 = _
    rw [atPC]
    exact addr_add base 16 3
  refine traceAt 19 (instAt 19) (s := a) loaded live atA (by decide) (by decide +kernel) (t := b) ?_ ?_
  · refine jumpSkipped a live .e 21 _ ?_ (by rw [atA]; exact addr_add base 19 2)
    rw [show Cc.eval .e a.flags = _ from testZero s, beq_eq_false_iff_ne.mpr nonempty]
  refine traceAt 21 (instAt 21) (s := b) loaded live rfl (by decide) (by decide +kernel) (t := c) ?_ ?_
  · erw [lea b .rdi .rdi 16 4 live]
    simp [a, b, c, loopCheck, testCount, Cpu.undefBit, flagsAt, move, Regs.get, addr,
      BitVec.add_assoc, show (↑(16:Int) : Val) = 16#64 from rfl]
  refine traceAt 25 (instAt 25) (s := c) loaded live rfl (by decide) (by decide +kernel) (t := d) ?_ ?_
  · erw [decrement c live]
    simp [a, b, c, d, loopCheck, testCount, Cpu.undefBit, flagsAt, move, Regs.set, addr,
      BitVec.add_assoc]
  refine traceAt 28 (instAt 28) (s := d) loaded live rfl (by decide) (by decide +kernel) ?_ (.nil _)
    (observed := by
      have addrEq : d.regs.rdi - 16#64 = s.regs.rdi := by
        change s.regs.rdi+16-16 = _
        bv_omega
      simp [observe, event]
      exact ⟨rfl, addrEq⟩)
  erw [compareMemory d .r9 .rdi (-16) 4 live]
  unfold compareStart pairAt
  simp [d, c, b, a, loopCheck, testCount, Cpu.undefBit, flagsAt, move, Regs.get, Regs.set,
    addr, BitVec.add_assoc, show 16#64 + (↑(-16:Int):Val) = 0#64 from rfl]

theorem compareStopRun (base : Val) (s : Cpu) (atPC : s.rip = addr base 16)
    (live : s.ms = none) (loaded : HasImage base s.mem) (nonempty : s.regs.rcx ≠ 0)
    (after : ¬ (queryIn s).stop < (pairAt s.mem s.regs.rdi).start) :
    Traced base s (secondTrace base s.regs.rdi) (comparedStop base s) := by
  have first := compareStartRun base s atPC live loaded nonempty
  let a := compareStart base s
  let b := {a with rip := addr base 34}
  apply appendTrace first
  refine traceAt 32 (instAt 32) (s := a) loaded live rfl (by decide) (by decide +kernel) (t := b) ?_ ?_
  · refine jumpSkipped a live .b (-18) _ ?_ (addr_add base 32 2)
    change Cc.eval .b (Flags.sub .q s.regs.r9 (pairAt s.mem s.regs.rdi).start _) = false
    rw [carry]; exact decide_eq_false after
  refine traceAt 34 (instAt 34) (s := b) loaded live rfl (by decide) (by decide +kernel) ?_ (.nil _)
    (observed := by
      have addrEq : b.regs.rdi - 8#64 = s.regs.rdi+8#64 := by
        change s.regs.rdi+16-8 = _
        bv_omega
      simp [observe, event]
      exact ⟨rfl, addrEq⟩)
  erw [compareMemory b .r8 .rdi (-8) 4 live]
  unfold comparedStop pairAt
  simp [b, a, compareStart, loopCheck, testCount, Cpu.undefBit, flagsAt, move, Regs.get,
    Regs.set, addr, BitVec.add_assoc]
  rfl

def LoopNext (base : Val) (s t : Cpu) : Prop :=
  Stable s t ∧ t.rip = addr base 16 ∧ t.regs.rdi = s.regs.rdi + 16 ∧
  t.regs.rax = s.regs.rax ∧ t.regs.rcx = s.regs.rcx - 1 ∧ queryIn t = queryIn s

theorem nextAfter (base : Val) (s : Cpu) (atPC : s.rip = addr base 16)
    (live : s.ms = none) (loaded : HasImage base s.mem) (nonempty : s.regs.rcx ≠ 0)
    (after : (queryIn s).stop < (pairAt s.mem s.regs.rdi).start)
    (canon : canonical (addr base 16) = true) :
    ∃ t, Traced base s (firstTrace base s.regs.rdi ++ [event base 32]) t ∧ LoopNext base s t := by
  let a := compareStart base s
  let t := {a with rip := addr base 16}
  refine ⟨t, appendTrace (compareStartRun base s atPC live loaded nonempty) ?_,
    Stable.refl s, rfl, rfl, rfl, rfl, rfl⟩
  refine traceAt 32 (instAt 32) (s := a) loaded live rfl (by decide) (by decide +kernel) ?_ (.nil _)
  refine jumpTaken a live .b (-18) _ ?_ ?_ canon
  · change Cc.eval .b (Flags.sub .q s.regs.r9 (pairAt s.mem s.regs.rdi).start _) = true
    rw [carry]
    exact decide_eq_true after
  · change addr base 32 + 2#64 + (-18 : Val) = _
    simp [addr, BitVec.add_assoc]

theorem nextBefore (base : Val) (s : Cpu) (atPC : s.rip = addr base 16)
    (live : s.ms = none) (loaded : HasImage base s.mem) (nonempty : s.regs.rcx ≠ 0)
    (after : ¬ (queryIn s).stop < (pairAt s.mem s.regs.rdi).start)
    (before : (pairAt s.mem s.regs.rdi).stop < (queryIn s).start)
    (canon : canonical (addr base 16) = true) :
    ∃ t, Traced base s (secondTrace base s.regs.rdi ++ [event base 38]) t ∧ LoopNext base s t := by
  let a := comparedStop base s
  let t := {a with rip := addr base 16}
  refine ⟨t, appendTrace (compareStopRun base s atPC live loaded nonempty after) ?_,
    Stable.refl s, rfl, rfl, rfl, rfl, rfl⟩
  refine traceAt 38 (instAt 38) (s := a) loaded live rfl (by decide) (by decide +kernel) ?_ (.nil _)
  refine jumpTaken a live .a (-24) _ ?_ ?_ canon
  · change Cc.eval .a (Flags.sub .q s.regs.r8 (pairAt s.mem s.regs.rdi).stop _) = true
    rw [above]
    exact decide_eq_true before
  · change addr base 38 + 2#64 + (-24 : Val) = _
    simp [addr, BitVec.add_assoc]

theorem matched (base : Val) (s : Cpu) (atPC : s.rip = addr base 16)
    (live : s.ms = none) (loaded : HasImage base s.mem) (nonempty : s.regs.rcx ≠ 0)
    (after : ¬ (queryIn s).stop < (pairAt s.mem s.regs.rdi).start)
    (before : ¬ (pairAt s.mem s.regs.rdi).stop < (queryIn s).start)
    (zero : s.regs.rax = 0) :
    ∃ t, Traced base s (secondTrace base s.regs.rdi ++ [event base 38,event base 40]) t ∧ Stable s t ∧
      t.rip = addr base 42 ∧ t.regs.rax = 1 := by
  let a := comparedStop base s
  let b := {a with rip := addr base 40}
  let t := move (flagsAt b (Flags.inc .d 0 b.flags) (addr base 42)) .rax 1 (addr base 42)
  refine ⟨t, appendTrace (compareStopRun base s atPC live loaded nonempty after) ?_,
    Stable.refl s, rfl, rfl⟩
  refine traceAt 38 (instAt 38) (s := a) loaded live rfl (by decide) (by decide +kernel) (t := b) ?_ ?_
  · refine jumpSkipped a live .a (-24) _ ?_ (addr_add base 38 2)
    change Cc.eval .a (Flags.sub .q s.regs.r8 (pairAt s.mem s.regs.rdi).stop _) = false
    rw [above]
    exact decide_eq_false before
  refine traceAt 40 (instAt 40) (s := b) loaded live rfl (by decide) (by decide +kernel) ?_ (.nil _)
  erw [incrementResult b live (by exact zero)]
  exact congrArg (fun pc => move (flagsAt b (Flags.inc .d 0 b.flags) pc) .rax 1 pc) (addr_add base 40 2)

def retAddr (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

theorem finish (base : Val) (s : Cpu) (atPC : s.rip = addr base 42)
    (live : s.ms = none) (loaded : HasImage base s.mem)
    (writeCodeApart : HasImage base (s.mem.writeSize .q s.regs.rdx s.regs.rax))
    (writeStackApart : (s.mem.writeSize .q s.regs.rdx s.regs.rax).readSize .q s.regs.rsp = retAddr s)
    (canon : canonical (retAddr s) = true) :
    ∃ t, Traced base s (tailTrace base s.regs.rdx s.regs.rsp) t ∧ t.ms = none ∧ t.rip = retAddr s ∧
      t.mem = s.mem.writeSize .q s.regs.rdx s.regs.rax ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧
      t.regs.r15 = s.regs.r15 := by
  let a := memAt s (s.mem.writeSize .q s.regs.rdx s.regs.rax) (addr base 45)
  let b := clear a
  let t := {b with regs := {b.regs with rsp := b.regs.rsp+8}, rip := retAddr s}
  refine ⟨t, ?_, live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine traceAt 42 (instAt 42) loaded live atPC (by decide) (by decide +kernel) (t := a) ?_ ?_
  · erw [store s .rax .rdx 0 3 live, atPC]
    simp [a, Regs.get, show (↑(0:Int) : Val) = 0#64 from rfl, addr_add base 42 3]
  refine traceAt 45 (instAt 45) (s := a) writeCodeApart live rfl (by decide) (by decide +kernel)
    (t := b) (clearStatus a live) ?_
  refine traceAt 47 (instAt 47) (s := b) writeCodeApart live (addr_add base 45 2)
    (by decide) (by decide +kernel) ?_ (.nil _)
    (observed := by unfold observe event; congr 2; exact addr_add base 45 2)
  erw [returnToCaller b live (by change canonical ((s.mem.writeSize .q s.regs.rdx s.regs.rax).readSize .q s.regs.rsp) = true; rwa [writeStackApart])]
  change { b with regs := { b.regs with rsp := b.regs.rsp + 8 }, rip :=
    (s.mem.writeSize .q s.regs.rdx s.regs.rax).readSize .q s.regs.rsp } = t
  rw [writeStackApart]

def pairsFrom (mem : Mem) (pointer : Val) : Nat → List Interval
  | 0 => []
  | n + 1 => pairAt mem pointer :: pairsFrom mem (pointer + 16) n

def path : List Quic.CrxTouches.Inspection → List Nat
  | [] => []
  | .afterQuery :: more => [16,19,21,25,28,32] ++ path more
  | .beforeQuery :: more => [16,19,21,25,28,32,34,38] ++ path more
  | .touch :: more => [16,19,21,25,28,32,34,38,40] ++ path more
  | .exhausted :: more => [16,19] ++ path more

def scanTrace (base cursor : Val) : List Quic.CrxTouches.Inspection → List Obs
  | [] => []
  | .afterQuery :: more => (firstTrace base cursor ++ [event base 32]) ++ scanTrace base (cursor+16) more
  | .beforeQuery :: more => (secondTrace base cursor ++ [event base 38]) ++ scanTrace base (cursor+16) more
  | .touch :: more => (secondTrace base cursor ++ [event base 38,event base 40]) ++ scanTrace base (cursor+16) more
  | .exhausted :: more => checkTrace base ++ scanTrace base cursor more

theorem traceLength (base cursor : Val) (es : List Quic.CrxTouches.Inspection) :
    (scanTrace base cursor es).length = (path es).length := by
  induction es generalizing cursor with
  | nil => rfl
  | cons i is ih => cases i <;> simp [scanTrace, path, firstTrace, secondTrace, checkTrace, ih]

theorem scanExecution (base : Val) (s : Cpu) (count : Nat) (limit : count ≤ 4)
    (atPC : s.rip = addr base 16) (live : s.ms = none) (loaded : HasImage base s.mem)
    (n : s.regs.rcx = BitVec.ofNat 64 count) (zero : s.regs.rax = 0)
    (canonLoop : canonical (addr base 16) = true) (canonExit : canonical (addr base 42) = true) :
    let observed := scan (queryIn s) (pairsFrom s.mem s.regs.rdi count)
    ∃ t, Traced base s (scanTrace base s.regs.rdi observed.1) t ∧ Stable s t ∧
      t.rip = addr base 42 ∧ t.regs.rax = observed.2 := by
  induction count generalizing s with
  | zero =>
    obtain ⟨t,steps,stable,pc,value⟩ := empty base s atPC live loaded n canonExit
    exact ⟨t,steps,stable,pc,value.trans zero⟩
  | succ count ih =>
    have nonempty : s.regs.rcx ≠ 0 := by
      rw [n]
      intro eq
      have he := congrArg BitVec.toNat eq
      have fit : count + 1 < 2^64 := by omega
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at he
    let q := queryIn s
    let p := pairAt s.mem s.regs.rdi
    simp only [pairsFrom, scan]
    have stepNext (t : Cpu) (events : List Obs) (step : Traced base s events t)
        (valid : LoopNext base s t) :
        ∃ u, Traced base s (events ++ scanTrace base (s.regs.rdi+16) (scan q (pairsFrom s.mem (s.regs.rdi+16) count)).1) u ∧
          Stable s u ∧ u.rip = addr base 42 ∧
          u.regs.rax = (scan q (pairsFrom s.mem (s.regs.rdi + 16) count)).2 := by
      obtain ⟨stable, pc, cursor, value, ctr, query⟩ := valid
      have newCount : t.regs.rcx = BitVec.ofNat 64 count := by
        rw [ctr, n, BitVec.ofNat_add]
        change BitVec.ofNat 64 count + 1 - 1 = _
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      obtain ⟨u, tail, stableTail, fin, result⟩ :=
        ih t (by omega) pc (stable.2.1.trans live) (by rwa [stable.1]) newCount (value.trans zero)
      rw [stable.1, cursor, query] at tail result
      exact ⟨u,appendTrace step tail,stable.trans stableTail,fin,result⟩
    by_cases after : q.stop < p.start
    · rw [if_pos after]
      obtain ⟨t, steps, next⟩ := nextAfter base s atPC live loaded nonempty after canonLoop
      exact stepNext t _ steps next
    · rw [if_neg after]
      by_cases before : p.stop < q.start
      · rw [if_pos before]
        obtain ⟨t, steps, next⟩ := nextBefore base s atPC live loaded nonempty after before canonLoop
        exact stepNext t _ steps next
      · rw [if_neg before]
        exact matched base s atPC live loaded nonempty after before zero

theorem pairsFrom_length (m : Mem) (p : Val) (n : Nat) :
    (pairsFrom m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [pairsFrom, ih]

theorem path_bound (es : List Quic.CrxTouches.Inspection) : (path es).length ≤ 9 * es.length := by
  induction es with
  | nil => decide
  | cons ins es ih => cases ins <;> simp [path] <;> omega

def params (s : Cpu) : Interval := pairAt s.mem s.regs.rsi
def countAtEntry (s : Cpu) : Nat := (s.mem.readSize .q s.regs.rdi).toNat
def activePairs (s : Cpu) : List Interval := pairsFrom s.mem (s.regs.rdi + 8) (countAtEntry s)

theorem fetchedExecution (base : Val) (s : Cpu)
    (atPC : s.rip = base) (live : s.ms = none) (loaded : HasImage base s.mem)
    (limit : countAtEntry s ≤ 4) (canonLoop : canonical (addr base 16) = true)
    (canonExit : canonical (addr base 42) = true) (canonReturn : canonical (retAddr s) = true)
    (separateCode : ∀ value, HasImage base (s.mem.writeSize .q s.regs.rdx value))
    (separateStack : ∀ value, (s.mem.writeSize .q s.regs.rdx value).readSize .q s.regs.rsp = retAddr s) :
    let events := headTrace base s.regs.rdi s.regs.rsi ++
      scanTrace base (s.regs.rdi+8) (scan (params s) (activePairs s)).1 ++ tailTrace base s.regs.rdx s.regs.rsp
    ∃ t, Traced base s events t ∧ t.ms = none ∧ t.rip = retAddr s ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (result (params s) (activePairs s)) ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      events.length ≤ 9 * (countAtEntry s + 1) + 8 := by
  obtain ⟨head, stableHead, pc, ptr, ctr, zero, query⟩ := prologueRun base s atPC live loaded
  let a := prologue base s
  have aCount : a.regs.rcx = BitVec.ofNat 64 (countAtEntry s) := by
    rw [ctr, countAtEntry, BitVec.ofNat_toNat]; simp
  obtain ⟨b, loop, stableLoop, pcB, value⟩ :=
    scanExecution base a _ limit pc (stableHead.2.1.trans live) (by rwa [stableHead.1])
      aCount zero canonLoop canonExit
  have stable := stableHead.trans stableLoop
  rw [query, stableHead.1, ptr] at loop value
  have value' : b.regs.rax = result (params s) (activePairs s) := value.trans (scan_result _ _)
  obtain ⟨hm, hmstat, hrdx, hrsp, hrbx, hrbp, hr12, hr13, hr14, hr15⟩ := stable
  have sameReturn : retAddr b = retAddr s := by unfold retAddr; rw [hm, hrsp]
  obtain ⟨t, tail, liveT, ret, memory, status, sp, rbx, rbp, r12, r13, r14, r15⟩ :=
    finish base b pcB (hmstat.trans live) (by rwa [hm]) (by rw [hm, hrdx]; exact separateCode _)
      (by rw [hm, hrdx, hrsp, sameReturn]; exact separateStack _) (by rwa [sameReturn])
  rw [hrdx, hrsp] at tail
  refine ⟨t, appendTrace (appendTrace head loop) tail, liveT, ret.trans sameReturn,
    ?_, status, ?_, rbx.trans hrbx, rbp.trans hrbp, r12.trans hr12, r13.trans hr13,
    r14.trans hr14, r15.trans hr15, ?_⟩
  · rwa [hm, hrdx, value'] at memory
  · rwa [hrsp] at sp
  · have paths := path_bound (scan (params s) (activePairs s)).1
    have results := scan_bound (params s) (activePairs s)
    rw [show (activePairs s).length = countAtEntry s from pairsFrom_length _ _ _] at results
    simp only [headTrace, tailTrace, List.length_append, List.length_cons, List.length_nil, traceLength]
    omega

end Quic.CrxTouches.X86_64
