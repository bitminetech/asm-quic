import Proofs.QuicPeerIDOkARM64Setup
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

def idPtr (s : State) := loc s 158

def agrees (s : State) (m : Memory) :=
  collect m.read8 (idPtr s) (idSize (size s)) = peerID (collect s.mem.read8 (host s) (size s))

structure Prepared (base : Address) (s t : State) : Prop where
  pc : t.pc = base+324
  live : t.status = .Running
  sp : t.sp = buf s
  bp : reg t 20 = tls s
  len : reg t 22 = BitVec.ofNat 64 (idSize (size s))
  stable : Stable s t.mem
  bytes : agrees s t.mem

theorem idNext (s : State) : idPtr s+1 = loc s 159 := locAdd s 158 1
theorem idBody (s : State) : idPtr s+2 = loc s 160 := locAdd s 158 2

theorem direct (h : Copied base s t true) : agrees s t.mem := by
  have small : size s ≤ 42 := of_decide_eq_true h.mode.symm
  have hdr := h.header
  simp only [Header,if_true] at hdr
  have first : t.mem.read8 (idPtr s) = 0 := hdr.1
  have data : collect t.mem.read8 (loc s 160) (size s) = collect s.mem.read8 (host s) (size s) := h.bytes
  have length : (collect s.mem.read8 (host s) (size s)).length = size s := by simp [collect]
  have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (size s)).setWidth 8) = UInt8.ofNat (size s) := by
    apply UInt8.toBitVec_inj.mp
    change (BitVec.ofNat 64 (size s)).setWidth 8 = BitVec.ofNat 8 (size s)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  rw [agrees,idSize,if_pos small,prefixed,peerID,length,if_pos small,first,idNext,idBody,hdr.2,data,byte]
  rfl

structure Long (base : Address) (s t : State) : Prop where
  pc : t.pc = base+292
  live : t.status = .Running
  sp : t.sp = buf s
  bp : reg t 20 = tls s
  stable : Stable s t.mem
  header : Header s t.mem false
  bytes : collect t.mem.read8 (loc s 24) (size s) = collect s.mem.read8 (host s) (size s)

def backShortLog (base : Address) (s : State) : List Event :=
  [⟨base+96,4,[(.read,loc s 312,8)]⟩,⟨base+100,4,[]⟩,⟨base+152,4,[]⟩,⟨base+156,4,[]⟩]

theorem backShort (e : Entry base delta s) (h : Copied base s t true) :
    ∃ u, Path base delta t (backShortLog base s) u ∧ Prepared base s u := by
  have code := h.stable.code e
  have pc : t.pc = offset base (4*24) := h.pc
  have p := one (s:=t) (k:=24) code (by decide) pc h.live (dec24 e)
    (op24_eq _ _ (bufAlign e h.sp) (by rw [h.sp];exact h.stable.read e (i:=312) (by decide)))
  let w := op24 t
  have pv : w.pc = offset base (4*25) := stepPC (v:=t) (i:=24) pc rfl
  have l := one (s:=w) (k:=25) code (by decide) pv h.live (dec25 e) (op25_eq _ _)
  let y := op25 w
  have py : y.pc = offset base (4*38) := by
    change w.pc+52 = _
    rw [pv,offset,BitVec.add_assoc];rfl
  simp only [observe,h.sp] at p
  have r := one (s:=y) (k:=38) code (by decide) py h.live (dec38 e) (op38_eq _ _)
  let z := op38 y
  have pz : z.pc = offset base (4*39) := stepPC (v:=y) (i:=38) py rfl
  have b := one (s:=z) (k:=39) code (by decide) pz h.live (dec39 e) (op39_eq _ _)
  refine ⟨_,p.trans (l.trans (r.trans b)),?_,h.live,h.sp,h.bp,?_,h.stable,direct (t:=t) h⟩
  · change z.pc+168 = _
    rw [pz,offset,BitVec.add_assoc];rfl
  · change reg t 21 + 2 = _
    rw [idSize,if_pos (of_decide_eq_true h.mode.symm),h.count,BitVec.ofNat_add];rfl

def backLongLog (base : Address) (s : State) : List Event :=
  [⟨base+236,4,[(.read,loc s 312,8)]⟩,⟨base+240,4,[]⟩]

theorem backLong (e : Entry base delta s) (h : Copied base s t false) :
    ∃ u, Path base delta t (backLongLog base s) u ∧ Long base s u := by
  have code := h.stable.code e
  have pc : t.pc = offset base (4*59) := h.pc
  have p := one (s:=t) (k:=59) code (by decide) pc h.live (dec59 e)
    (op59_eq _ _ (bufAlign e h.sp) (by rw [h.sp];exact h.stable.read e (i:=312) (by decide)))
  let w := op59 t
  have pv : w.pc = offset base (4*60) := stepPC (v:=t) (i:=59) pc rfl
  have l := one (s:=w) (k:=60) code (by decide) pv h.live (dec60 e) (op60_eq _ _)
  let y := op60 w
  have py : y.pc = offset base (4*73) := by
    change w.pc+52 = _
    rw [pv,offset,BitVec.add_assoc];rfl
  simp only [observe,h.sp] at p
  exact ⟨y,p.trans l,py,h.live,h.sp,h.bp,h.stable,h.header,h.bytes⟩

end Quic.PeerIDOk.ARM64
