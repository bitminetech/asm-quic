import Proofs.QuicInitialDeriveRISCV64Passing

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}

def clientExpandLog (base : Address) : List Event :=
  [quiet base 240,quiet base 242,quiet base 246,quiet base 250,
   quiet base 252,quiet base 254,quiet base 256,quiet base 260,quiet base 264]

theorem clientExpand (e : Entry p base s perm)
    (h : Phase p base s t 240 done) :
    ∃ u, Path base t (clientExpandLog base) u ∧ ForExpand p base s u .client 268 done := by
  have h240 := h
  obtain ⟨p240,a242⟩ := h240.pos.addi e h240.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 208 site240
  have h242 := Phase.advance a242 h240 (by decide)
  obtain ⟨p242,a246⟩ := h242.pos.upper e site242
  have h246 := Phase.advance a246 h242 (by decide)
  obtain ⟨p246,a250⟩ := h246.pos.addi e (written h246.pos (by decide)) (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (-446) site246
  have lab : offset base 242 + 4096 + sign_extend (m:=64) (-446 : BitVec 12) =
      atByte (pointers base s).pool Side.client.offset := by
    change base+242+4096+(-446 : Address) = base+3872+20
    bv_omega
  rw [lab] at p246 a250
  have h250 := Phase.advance a250 h246 (by decide)
  obtain ⟨p250,a252⟩ := h250.pos.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 9 site250
  rw [show (0 : Address) + sign_extend (m:=64) (9 : BitVec 12) = 9 from BitVec.zero_add _] at p250 a252
  have h252 := Phase.advance a252 h250 (by decide)
  obtain ⟨p252,a254⟩ := h252.pos.addi e (zero _) (.inl rfl) 13 (valid 13 (by decide)) 0 site252
  rw [show (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = 0 from BitVec.zero_add _] at p252 a254
  have h254 := Phase.advance a254 h252 (by decide)
  obtain ⟨p254,a256⟩ := h254.pos.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 0 site254
  rw [show (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = 0 from BitVec.zero_add _] at p254 a256
  have h256 := Phase.advance a256 h254 (by decide)
  obtain ⟨p256,a260⟩ := h256.pos.addi e (zero _) (.inl rfl) 15 (valid 15 (by decide)) 32 site256
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p256 a260
  have h260 := Phase.advance a260 h256 (by decide)
  obtain ⟨p260,a264⟩ := h260.pos.addi e h260.sp (.inr (valid 2 (by decide))) 16 (valid 16 (by decide)) 240 site260
  have h264 := Phase.advance a264 h260 (by decide)
  have eq : offset base 264 + (-1064 : BitVec 21).signExtend 64 = expandPC base := by
    change base+264+(-1064 : Address) = base-800
    bv_omega
  obtain ⟨p264,pc,ra,f⟩ := h264.pos.call e (-1064) site264 eq (subEven (i:=800) e (by decide))
  refine ⟨_,p240.trans (p242.trans (p246.trans (p250.trans (p252.trans (p254.trans (p256.trans (p260.trans p264))))))),⟨h264.issue f ra,pc,?_⟩⟩
  · apply expandArgs
    · exact (carried a264 (carried a260 (carried a256 (carried a254 (carried a252 (carried a250 (carried a246 (written a242 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a264 (carried a260 (carried a256 (carried a254 (carried a252 (written a250 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a264 (carried a260 (carried a256 (carried a254 (written a252 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a264 (carried a260 (carried a256 (written a254 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a264 (carried a260 (written a256 (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a264 (written a260 (by decide)) (by decide)).call (by decide)
    · exact (written a264 (by decide)).call (by decide)

#print axioms clientExpand

def clientDeriveLog (base : Address) : List Event :=
  [quiet base 268,quiet base 270,quiet base 272]

theorem clientDerive (e : Entry p base s perm)
    (h : Phase p base s t 268 done) (key : keyAt p base s t .client) :
    ∃ u, Path base t (clientDeriveLog base) u ∧ ForDerive p base s u .client 276 done := by
  have h268 := h
  obtain ⟨p268,a270⟩ := h268.pos.addi e h268.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 240 site268
  have h270 := Phase.advance a270 h268 (by decide)
  obtain ⟨p270,a272⟩ := h270.pos.addReg e (zero _) h270.outPtr (.inl rfl) (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) site270
  rw [show (0 : Address) + dst s = atByte (dst s) Side.client.start by simp [atByte,Side.start]] at p270 a272
  have h272 := Phase.advance a272 h270 (by decide)
  have eq : offset base 272 + (-512 : BitVec 21).signExtend 64 = derivePC base := by
    change base+272+(-512 : Address) = base-240
    bv_omega
  obtain ⟨p272,pc,ra,f⟩ := h272.pos.call e (-512) site272 eq (subEven (i:=240) e (by decide))
  refine ⟨_,p268.trans (p270.trans p272),⟨h272.issue f ra,pc,?_,?_⟩⟩
  · apply deriveArgs
    · exact (carried a272 (written a270 (by decide)) (by decide)).call (by decide)
    · exact (written a272 (by decide)).call (by decide)
  · unfold keyAt
    rw [readCall,readSet,readSet]
    exact key

#print axioms clientDerive

end Quic.InitialDerive.RISCV64
