import Proofs.QuicPeerIDOkARM64Stack
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

def destIndex (q : Bool) : Nat := if q then 160 else 24
def dest (s : State) (q : Bool) := loc s (destIndex q)

def Header (s : State) (m : Memory) (q : Bool) :=
  if q then
    m.read8 (loc s 158) = 0 ∧ m.read8 (loc s 159) = (BitVec.ofNat 64 (size s)).setWidth 8
  else
    m.read64 (loc s 0) = 152 ∧ m.read64 (loc s 8) = 24 ∧
    m.read64 (loc s 16) = BitVec.ofNat 64 (size s)

structure Ready (base : Address) (s t : State) (q : Bool) : Prop where
  pc : t.pc = base + (if q then 52 else 192)
  live : t.status = .Running
  sp : t.sp = buf s
  bp : reg t 20 = tls s
  count : reg t 21 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  stable : Stable s t.mem
  header : Header s t.mem q

def stageLog (base : Address) (s : State) (q : Bool) : List Event :=
  if q then [⟨base+44,4,[(.write,loc s 158,1)]⟩,⟨base+48,4,[(.write,loc s 159,1)]⟩]
  else [⟨base+160,4,[(.write,loc s 16,8)]⟩,⟨base+164,4,[]⟩,⟨base+168,4,[]⟩,
    ⟨base+172,4,[]⟩,⟨base+176,4,[]⟩,⟨base+180,4,[(.write,buf s,8)]⟩,
    ⟨base+184,4,[]⟩,⟨base+188,4,[(.write,loc s 8,8)]⟩]

theorem stepPC {v w : State} (pc : v.pc = offset base (4*i))
    (adv : w.pc = v.pc+4) : w.pc = offset base (4*(i+1)) := by
  rw [adv,pc,offset,offset,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem loc0 (s : State) : loc s 0 = buf s := by simp [loc,offset]

theorem stageShort (e : Entry base delta s) (h : Chosen base s t) (short : size s ≤ 42) :
    ∃ u, Path base delta t (stageLog base s true) u ∧ Ready base s u true := by
  have pc := h.pc
  rw [if_pos short] at pc
  have a := one (s:=t) (k:=11) (h.stable.code e) (by decide) pc h.live (dec11 e)
    (op11_eq _ _ (bufAlign e h.sp) (by rw [h.sp];exact h.stable.grant e (i:=158) (by decide)))
  let v := op11 t
  have mv : v.mem = t.mem.write8 (loc s 158) 0 := by
    change t.mem.write8 (t.sp+158) 0 = _
    rw [h.sp];rfl
  have sv : Stable s v.mem := by rw [mv];exact h.stable.byte e (by decide) _
  have sp : v.sp = buf s := h.sp
  have pc12 : v.pc = offset base (4*12) := stepPC (v:=t) (i:=11) pc rfl
  have b := one (s:=v) (k:=12) (sv.code e) (by decide) pc12 h.live (dec12 e)
    (op12_eq _ _ (bufAlign e sp) (by rw [sp];exact sv.grant e (i:=159) (by decide)))
  have mem : (op12 v).mem = v.mem.write8 (loc s 159) ((BitVec.ofNat 64 (size s)).setWidth 8) := by
    change v.mem.write8 (v.sp+159) ((reg t 21).setWidth 8) = _
    rw [sp,h.length];rfl
  have log := a.trans b
  simp only [observe,h.sp,sp] at log
  refine ⟨_,log,stepPC (v:=v) (i:=12) pc12 rfl,h.live,sp,h.bp,h.length,
    (decide_eq_true short).symm,?_,?_⟩
  · rw [mem];exact sv.byte e (by decide) _
  · rw [mem,mv]
    refine ⟨?_,selfByte _ _ _⟩
    rw [otherByte e (by decide) (by decide) (by decide),selfByte]

end Quic.PeerIDOk.ARM64
