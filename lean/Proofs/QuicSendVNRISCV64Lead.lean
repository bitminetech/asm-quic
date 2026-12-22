import Proofs.QuicSendVNRISCV64Packet
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem storedReg {d : BitVec (8*n)} (_pos : At p base s (store p t next a n d) pc)
    (h : HasWord t k v) : HasWord (store p t next a n d) k v := h.stored

def leadLog (base : Address) (l : Layout) :=
  [touch base 188 false (l.slot+64) 1,quiet base 192,touch base 196 true (l.slot+64) 1,
    touch base 200 true (l.slot+64+1) 1,touch base 204 true (l.slot+64+2) 1,
    touch base 208 true (l.slot+64+3) 1,touch base 212 true (l.slot+64+4) 1]

theorem leading (e : Entry p base s perm) (h : Back p base s t) :
    ∃ u, Path base t (leadLog base (data p s)) u ∧ At p base s u 216 ∧
      Packet p s u 5 [nonce p s ||| 128,0,0,0,0] ∧ HasWord u 22 ((data p s).slot+64) := by
  have lim : 64+1 ≤ (data p s).size := by have := h.packet.slot.low;omega
  have grant : readAt p s ((data p s).slot+64) 1 :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (grantQueue h.packet.slot lim (.inl rfl) (by omega)))))))))
  obtain ⟨p188,a192⟩ := h.pos.load1 e h.dest (.inr (valid 22 (by decide))) 5 (valid 5 (by decide))
    0 site188 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) grant (by omega)
  simp only [mappedBytes] at p188 a192
  obtain ⟨p192,a196⟩ := a192.ori e (written a192 (by decide)) (valid 5 (by decide)) 128 site192
  have f196 := packetSet a196 (packetSet a192 h.packet (by decide)) (by decide)
  have d196 := carried a196 (carried a192 h.dest (by decide)) (by decide)
  rw [obs188 base h.dest] at p188
  obtain ⟨p196,a200,f200⟩ := f196.byte a196 e d196 (written a196 (by decide))
    (.inr (valid 22 (by decide))) (.inr (valid 5 (by decide))) 0 site196
    (by rw [BitVec.add_assoc];rfl) (by unfold packetSize;omega)
    (nonce p s ||| 128) (by rw [nonceBit,h.result])
  rw [obs196 base d196] at p196
  have d200 := storedReg a200 d196
  obtain ⟨p200,a204,f204⟩ := f200.byte a200 e d200 (zero _)
    (.inr (valid 22 (by decide))) (.inl rfl) 1 site200
    (by rw [BitVec.add_assoc];rfl) (by unfold packetSize;omega)
    0 rfl
  rw [obs200 base d200] at p200
  have d204 := storedReg a204 d200
  obtain ⟨p204,a208,f208⟩ := f204.byte a204 e d204 (zero _)
    (.inr (valid 22 (by decide))) (.inl rfl) 2 site204
    (by rw [BitVec.add_assoc];rfl) (by unfold packetSize;omega)
    0 rfl
  rw [obs204 base d204] at p204
  have d208 := storedReg a208 d204
  obtain ⟨p208,a212,f212⟩ := f208.byte a208 e d208 (zero _)
    (.inr (valid 22 (by decide))) (.inl rfl) 3 site208
    (by rw [BitVec.add_assoc];rfl) (by unfold packetSize;omega)
    0 rfl
  rw [obs208 base d208] at p208
  have d212 := storedReg a212 d208
  obtain ⟨p212,a216,f216⟩ := f212.byte a212 e d212 (zero _)
    (.inr (valid 22 (by decide))) (.inl rfl) 4 site212
    (by rw [BitVec.add_assoc];rfl) (by unfold packetSize;omega)
    0 rfl
  rw [obs212 base d212] at p212
  have d216 := storedReg a216 d212
  exact ⟨_,p188.trans (p192.trans (p196.trans (p200.trans (p204.trans (p208.trans p212))))),a216,f216,d216⟩

#print axioms leading
end Quic.SendVN.RISCV64
