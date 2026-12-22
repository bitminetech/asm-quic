import Proofs.QuicSendVNARM64Emit
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


def leadLog (base a hdr : Address) : List Event :=
  [⟨base+232,4,[(.read,a,1)]⟩,⟨base+236,4,[]⟩,⟨base+240,4,[(.write,a,1)]⟩,
   ⟨base+244,4,[(.write,a+1,4)]⟩,⟨base+248,4,[(.read,hdr+24,8)]⟩,
   ⟨base+252,4,[(.write,a+5,1)]⟩,⟨base+256,4,[]⟩,⟨base+260,4,[(.read,hdr+16,8)]⟩]

theorem masked (b : BitVec 8) :
    UInt8.ofBitVec (((((b.setWidth 64).setWidth 32) ||| 128#32).setWidth 64).setWidth 8) =
      UInt8.ofBitVec b ||| 128 := by
  apply UInt8.eq_of_toBitVec_eq
  simp
  all_goals bv_decide

theorem truncated (n : Nat) :
    UInt8.ofBitVec ((BitVec.ofNat 64 n).setWidth 8) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  simp
  all_goals rfl

theorem startPacket (e : Entry os base s) (d : Drawn base s t) :
    ∃ u, Path base t (leadLog base ((data s).slot+64) (reg s 0)) u ∧
      At base s u 264 (changed s) ∧ reg u 0 = offset (data s).slot 70 ∧
      reg u 1 = (data s).scid ∧ reg u 2 = BitVec.ofNat 64 (data s).s ∧
      reg u 22 = (data s).slot ∧ Payload s u.mem 6 (lead (data s) (nonce s)) := by
  have h := d.atSite
  have low := h.ready.slot.low
  have read : t.mem.canRead (reg t 24) 1 = true := by
    rw [d.packet]
    have room : (data s).used + (data s).size ≤ (data s).extent := h.ready.slot.fit
    change t.mem.canRead (offset (data s).slot 64) 1 = true
    rw [Slot.atList]
    exact h.ready.stable.keep.readable _ _ (e.listRead _ _ (by omega))
  have write : t.mem.canWrite (reg t 24) 1 = true := by
    rw [d.packet];exact h.ready.permit e (i:=64) (by omega)
  let z58 := t
  have pc58 : z58.pc = base+232 := h.pc
  have code := h.ready.stable.code e
  have p58 := one (s:=z58) (k:=58) code (by decide) pc58 h.live dec58
    (op58_eq _ _ read)
  let z59 := op58 z58
  have pc59 : z59.pc = base+236 := by
    change z58.pc+4 = _
    rw [pc58,BitVec.add_assoc];rfl
  have p59 := one (s:=z59) (k:=59) code (by decide) pc59 h.live dec59
    (op59_eq _ _)
  let z60 := op59 z59
  have pc60 : z60.pc = base+240 := by
    change z59.pc+4 = _
    rw [pc59,BitVec.add_assoc];rfl
  have p60 := one (s:=z60) (k:=60) code (by decide) pc60 h.live dec60
    (op60_eq _ _ write)
  let z61 := op60 z60
  have pc61 : z61.pc = base+244 := by
    change z60.pc+4 = _
    rw [pc60,BitVec.add_assoc];rfl
  let b := t.mem.read8 ((data s).slot+64)
  have m1 : z61.mem = t.mem.write8 (offset (data s).slot (64+0))
      (((((b.setWidth 64).setWidth 32) ||| 128#32).setWidth 64).setWidth 8) := by
    unfold b
    change t.mem.write8 (reg t 24)
      ((((((t.mem.read8 (reg t 24)).setWidth 64).setWidth 32) ||| 128#32).setWidth 64).setWidth 8) = _
    rw [d.packet];rfl
  have first : Ready s z61.mem (changed s) ∧ Payload s z61.mem 1 [nonce s ||| 128] := by
    rw [m1]
    have q := h.ready.emitByte e (Filled.start d.prefixData) (by unfold packetSize;omega)
      (((((b.setWidth 64).setWidth 32) ||| 128#32).setWidth 64).setWidth 8)
    dsimp only at q
    rw [masked,show UInt8.ofBitVec b = nonce s from d.firstByte] at q
    exact q
  have versionWrite : z61.mem.canWrite (reg t 24+1) 4 = true := by
    rw [d.packet,BitVec.add_assoc];exact first.1.permit e (i:=65) (by omega)
  have p61 := one (s:=z61) (k:=61) (first.1.stable.code e) (by decide) pc61 h.live dec61
    (op61_eq _ _ versionWrite)
  let z62 := op61 z61
  have pc62 : z62.pc = base+248 := by
    change z61.pc+4 = _
    rw [pc61,BitVec.add_assoc];rfl
  have m2 : z62.mem = z61.mem.write32 (offset (data s).slot (64+1)) 0 := by
    change z61.mem.write32 (reg t 24+1) 0 = _
    rw [d.packet,BitVec.add_assoc];rfl
  have version : Ready s z62.mem (changed s) ∧ Payload s z62.mem 5 [nonce s ||| 128,0,0,0,0] := by
    rw [m2]
    exact first.1.emitFour e first.2 (by unfold packetSize;omega) 0
  have code2 := version.1.stable.code e
  have rd : z62.mem.canRead (reg t 20+24) 8 = true := by
    rw [h.header]
    exact version.1.stable.keep.readable _ _ (e.headerRead 24 8 (by decide))
  have p62 := one (s:=z62) (k:=62) code2 (by decide) pc62 h.live dec62
    (op62_eq _ _ rd)
  let z63 := op62 z62
  have pc63 : z63.pc = base+252 := by
    change z62.pc+4 = _
    rw [pc62,BitVec.add_assoc];rfl
  have size : reg z63 2 = BitVec.ofNat 64 (data s).s := by
    change (z62.mem.read64 (reg t 20+24)).setWidth 64 = _
    rw [h.header,BitVec.setWidth_eq]
    refine (version.1.stable.header e (i:=24) (by decide)).trans ?_
    simp [data,layout,offset]
  have wr : z62.mem.canWrite (reg t 24+5) 1 = true := by
    rw [d.packet,BitVec.add_assoc];exact version.1.permit e (i:=69) (by omega)
  have p63 := one (s:=z63) (k:=63) code2 (by decide) pc63 h.live dec63
    (op63_eq _ _ wr)
  let z64 := op63 z63
  have pc64 : z64.pc = base+256 := by
    change z63.pc+4 = _
    rw [pc63,BitVec.add_assoc];rfl
  have m3 : z64.mem = z62.mem.write8 (offset (data s).slot (64+5))
      ((BitVec.ofNat 64 (data s).s).setWidth 8) := by
    change z62.mem.write8 (reg t 24+5) ((reg z63 2).setWidth 8) = _
    rw [size,d.packet,BitVec.add_assoc];rfl
  have full : Ready s z64.mem (changed s) ∧ Payload s z64.mem 6 (lead (data s) (nonce s)) := by
    rw [m3]
    have q := version.1.emitByte e version.2 (by unfold packetSize;omega)
      ((BitVec.ofNat 64 (data s).s).setWidth 8)
    dsimp only at q
    rw [truncated] at q
    exact q
  have code3 := full.1.stable.code e
  have src : z64.mem.canRead (reg t 20+16) 8 = true := by
    rw [h.header]
    exact full.1.stable.keep.readable _ _ (e.headerRead 16 8 (by decide))
  have p64 := one (s:=z64) (k:=64) code3 (by decide) pc64 h.live dec64
    (op64_eq _ _)
  let z65 := op64 z64
  have pc65 : z65.pc = base+260 := by
    change z64.pc+4 = _
    rw [pc64,BitVec.add_assoc];rfl
  have p65 := one (s:=z65) (k:=65) code3 (by decide) pc65 h.live dec65
    (op65_eq _ _ src)
  let z66 := op65 z65
  have pc66 : z66.pc = base+264 := by
    change z65.pc+4 = _
    rw [pc65,BitVec.add_assoc];rfl
  have path := p58.trans (p59.trans (p60.trans (p61.trans (p62.trans (p63.trans (p64.trans (p65)))))))
  have trace : Path base t (leadLog base ((data s).slot+64) (reg s 0)) z66 := by
    rw [← d.packet,← h.header];exact path
  refine ⟨_,trace,⟨pc66,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,full.1⟩,?_,?_,size,d.slot,full.2⟩
  · change reg t 24+6 = _
    rw [d.packet,BitVec.add_assoc];rfl
  · change (z64.mem.read64 (reg t 20+16)).setWidth 64 = _
    rw [h.header,BitVec.setWidth_eq];exact full.1.stable.header e (i:=16) (by decide)

#print axioms startPacket
end Quic.SendVN.ARM64
