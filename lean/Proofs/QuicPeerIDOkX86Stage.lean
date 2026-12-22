import Proofs.QuicPeerIDOkX86Stack
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def destIndex (q : Bool) : Nat := if q then 192 else 56
def dest (s : Cpu) (q : Bool) := loc s (destIndex q)

def Header (s : Cpu) (m : Mem) (q : Bool) :=
  if q then
    m.read (loc s 190) = 0 ∧ m.read (loc s 191) = (BitVec.ofNat 64 (size s)).setWidth 8
  else
    m.readSize .q (loc s 32) = 152 ∧ m.readSize .q (loc s 40) = 24 ∧
    m.readSize .q (loc s 48) = BitVec.ofNat 64 (size s)

structure Ready (base : Val) (s t : Cpu) (q : Bool) : Prop where
  pc : t.rip = base + (if q then 46 else 167)
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  bp : t.regs.rbp = tls s
  count : t.regs.r12 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  stable : Stable s t.mem
  header : Header s t.mem q

def stageLog (base : Val) (s : Cpu) (q : Bool) : List Event :=
  if q then [⟨base+30,8,[(.write,loc s 190,1)]⟩,⟨base+38,8,[(.write,loc s 191,1)]⟩]
  else [⟨base+144,5,[(.write,loc s 48,8)]⟩,⟨base+149,9,[(.write,loc s 32,8)]⟩,
    ⟨base+158,9,[(.write,loc s 40,8)]⟩]

theorem stage (e : Entry win base s) (h : Chosen base s t) (mode : q = decide (size s ≤ 42)) :
    ∃ u, Path base t (stageLog base s q) u ∧ Ready base s u q := by
  have stable : Stable s t.mem := by rw [h.saved];exact fun _ _ => rfl
  have pc := h.pc
  cases q
  case true =>
    have short := of_decide_eq_true mode.symm
    rw [if_pos short] at pc
    have a := single30 (stable.code e) pc h.live
    rw [h.sp] at a
    let v := op30 t
    have sv : Stable s v.mem := by
      change Stable s (t.mem.writeSize .b (t.regs.rsp+190) 0)
      rw [h.sp]
      exact stable.byte e (i:=190) (by decide) _
    have pc38 : v.rip = base+38 := by change t.rip+8 = _;rw [pc,BitVec.add_assoc];rfl
    have b := single38 (sv.code e) pc38 h.live
    have sp : v.regs.rsp = s.regs.rsp-344 := h.sp
    rw [sp] at b
    refine ⟨_,a.trans b,?_,h.live,h.forward,h.sp,h.bp,h.length,mode,?_,?_⟩
    · change v.rip+8 = base+46
      rw [pc38,BitVec.add_assoc];rfl
    · change Stable s (v.mem.writeSize .b (v.regs.rsp+191) _)
      rw [sp];exact sv.byte e (i:=191) (by decide) _
    · change Header s (v.mem.writeSize .b (v.regs.rsp+191) (t.regs.r12 &&& 255)) true
      rw [sp,h.length]
      constructor
      · rw [show s.regs.rsp-344+191 = loc s 191 from rfl,otherByte e (by decide) (by decide) (by decide)]
        change (t.mem.writeSize .b (t.regs.rsp+190) 0).read _ = _
        rw [h.sp]
        exact selfByte t.mem (loc s 190) 0
      · rw [show s.regs.rsp-344+191 = loc s 191 from rfl,selfByte]
        generalize BitVec.ofNat 64 (size s) = k
        simp only [BitVec.setWidth_and]
        exact BitVec.and_allOnes
  case false =>
    have long := of_decide_eq_false mode.symm
    rw [if_neg long] at pc
    have a := single144 (stable.code e) pc h.live
    rw [h.sp] at a
    let v := op144 t
    have sv : Stable s v.mem := by
      change Stable s (t.mem.writeSize .q (t.regs.rsp+48) t.regs.r12)
      rw [h.sp]
      exact stable.word e (i:=48) (by decide) _
    have pc149 : v.rip = base+149 := by change t.rip+5 = _;rw [pc,BitVec.add_assoc];rfl
    have b := single149 (sv.code e) pc149 h.live
    have sp : v.regs.rsp = s.regs.rsp-344 := h.sp
    rw [sp] at b
    let w := op149 v
    have sw : Stable s w.mem := by
      change Stable s (v.mem.writeSize .q (v.regs.rsp+32) 152)
      rw [sp]
      exact sv.word e (i:=32) (by decide) _
    have pc158 : w.rip = base+158 := by change v.rip+9 = _;rw [pc149,BitVec.add_assoc];rfl
    have c := single158 (sw.code e) pc158 h.live
    have sp' : w.regs.rsp = s.regs.rsp-344 := h.sp
    rw [sp'] at c
    refine ⟨_,a.trans (b.trans c),?_,h.live,h.forward,h.sp,h.bp,h.length,mode,?_,?_⟩
    · change w.rip+9 = base+167
      rw [pc158,BitVec.add_assoc];rfl
    · change Stable s (w.mem.writeSize .q (w.regs.rsp+40) 24)
      rw [sp'];exact sw.word e (i:=40) (by decide) _
    · change Header s (w.mem.writeSize .q (w.regs.rsp+40) 24) false
      have mw : w.mem = v.mem.writeSize .q (loc s 32) 152 := by
        change v.mem.writeSize .q (v.regs.rsp+32) 152 = _
        rw [sp];rfl
      have mv : v.mem = t.mem.writeSize .q (loc s 48) (BitVec.ofNat 64 (size s)) := by
        change t.mem.writeSize .q (t.regs.rsp+48) t.regs.r12 = _
        rw [h.sp,h.length];rfl
      rw [sp',show s.regs.rsp-344+40 = loc s 40 from rfl,mw,mv]
      refine ⟨?_,read_write_word _ _ _,?_⟩
      · rw [otherWord e (by decide) (by decide) (by decide),read_write_word]
      · rw [otherWord e (by decide) (by decide) (by decide),otherWord e (by decide) (by decide) (by decide),read_write_word]

end Quic.PeerIDOk.X86_64
