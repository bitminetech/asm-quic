import Proofs.QuicCvPutX86_64Memory

namespace Quic.CvPut.X86_64
open X86 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def numbered (k : Public) : Nat → List Site → List Row
  | _,[] => []
  | i,s::ss => (i,s.atKey k) :: numbered k (i+1) ss

theorem numbered_events (k : Public) (i : Nat) (xs : List Site) :
    (numbered k i xs).map Prod.snd = events k xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [numbered,ih,events]

theorem appendWalk {b xs ys s t u} (h : walk b xs s t) (g : walk b ys t u) :
    walk b (xs ++ ys) s u := by
  induction xs generalizing s with
  | nil => exact (show s = t from h).symm ▸ g
  | cons x xs ih =>
    obtain ⟨a,c,d,f⟩ := h
    exact ⟨a,c,d,ih f⟩

theorem cmpSize (v : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q v 154#64 f) = decide (v.toNat < 154) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc,Size.mask,qMask]
  try bv_omega

theorem cmpRole (v : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q v 0 f) = !(v != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,Value.isZero,
    Value.trunc,Size.mask,qMask]

def gateDone (k : Public) (s : Cpu) :=
  {s with
    flags := Flags.sub .q (s.mem.readSize .q s.regs.rdx) 154 s.flags,
    rip := if k.capacity < 154 then atOffset k.entry 172 else atOffset k.entry 13}

theorem checkGate (k : Public) (s : Cpu)
    (pc : s.rip = k.entry) (out : s.regs.rdx = k.output)
    (cap : (s.mem.readSize .q k.output).toNat = k.capacity) :
    walk k.entry (numbered k 0 gate) s (gateDone k s) := by
  simp (config := {decide := true}) [walk,numbered,gate,Site.atKey,scalar,gateDone,
    observe,selected,encodings,offsets,site,ReturnCanonical,pc,out,cmpSize,cap,
    Regs.get,Ea.addr,Ea.offset,atOffset]

def commonDone (k : Public) (s : Cpu) :=
  let m := firstMem s.mem k.output
  {s with
    regs := {s.regs with r8 := 0x2c332e3120534c54},
    flags := Flags.sub .q (m.readSize .q k.role) 0 s.flags,
    mem := m, rip := if !k.server then atOffset k.entry 103 else atOffset k.entry 91}

theorem commonWalk (k : Public) (s : Cpu)
    (pc : s.rip = atOffset k.entry 13) (out : s.regs.rdx = k.output)
    (role : s.regs.rdi = k.role)
    (server : ((firstMem s.mem k.output).readSize .q k.role != 0) = k.server) :
    walk k.entry (numbered k 2 common) s (commonDone k s) := by
  have h := cmpRole ((firstMem s.mem k.output).readSize .q k.role) s.flags
  rw [server] at h
  simp (config := {decide := true, maxSteps := 200000}) [walk,numbered,common,Site.atKey,scalar,commonDone,
    observe,selected,encodings,offsets,site,ReturnCanonical,pc,out,role,
    Regs.set,Regs.get,Ea.addr,Ea.offset,atOffset]
  refine ⟨?_, by repeat first | rfl | constructor⟩
  change (if Cc.e.eval (Flags.sub .q ((firstMem s.mem k.output).readSize .q k.role) 0 s.flags)
    then _ else _) = _
  rw [h]
  simp

def choice (k : Public) (s : Cpu) :=
  {s with
    regs := {s.regs with r8 := if k.server then 0x2072657672657320 else 0x20746e65696c6320},
    rip := atOffset k.entry 113}

def choiceRows (k : Public) :=
  if k.server then numbered k 17 serverPart else numbered k 19 clientPart

theorem choiceWalk (k : Public) (s : Cpu)
    (pc : s.rip = if !k.server then atOffset k.entry 103 else atOffset k.entry 91) :
    walk k.entry (choiceRows k) s (choice k s) := by
  cases hs : k.server <;>
    simp (config := {decide := true}) [hs,walk,numbered,choiceRows,serverPart,clientPart,Site.atKey,
      scalar,choice,observe,selected,encodings,offsets,site,ReturnCanonical,pc,Regs.set,atOffset]

def restDone (k : Public) (s : Cpu) :=
  {(logic s .d 0) with
    regs := {s.regs with r8 := 0x6669726556657461, rcx := 0},
    mem := lastMem s.mem k.output k.server, rip := atOffset k.entry 153}

theorem restWalk (k : Public) (s : Cpu)
    (pc : s.rip = atOffset k.entry 113) (out : s.regs.rdx = k.output)
    (word : s.regs.r8 = if k.server then 0x2072657672657320 else 0x20746e65696c6320) :
    walk k.entry (numbered k 20 rest) s (restDone k s) := by
  cases hs : k.server <;>
    simp (config := {decide := true, maxSteps := 200000}) [walk,numbered,rest,Site.atKey,scalar,restDone,
      observe,selected,encodings,offsets,site,ReturnCanonical,pc,out,word,hs,logic,Cpu.undefBit,Oracle.draw,
      Regs.set,Regs.get,Ea.addr,Ea.offset,atOffset] <;> rfl

end Quic.CvPut.X86_64
