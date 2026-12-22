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

def serverExpandLog (base : Address) : List Event :=
  [quiet base 276,quiet base 278,quiet base 282,quiet base 286,
   quiet base 288,quiet base 290,quiet base 292,quiet base 296,quiet base 300]

theorem serverExpand (e : Entry p base s perm)
    (h : Phase p base s t 276 done) :
    ∃ u, Path base t (serverExpandLog base) u ∧ ForExpand p base s u .server 304 done := by
  have h276 := h
  obtain ⟨p276,a278⟩ := h276.pos.addi e h276.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 208 site276
  have h278 := Phase.advance a278 h276 (by decide)
  obtain ⟨p278,a282⟩ := h278.pos.upper e site278
  have h282 := Phase.advance a282 h278 (by decide)
  obtain ⟨p282,a286⟩ := h282.pos.addi e (written h282.pos (by decide)) (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (-473) site282
  have lab : offset base 278 + 4096 + sign_extend (m:=64) (-473 : BitVec 12) =
      atByte (pointers base s).pool Side.server.offset := by
    change base+278+4096+(-473 : Address) = base+3872+29
    bv_omega
  rw [lab] at p282 a286
  have h286 := Phase.advance a286 h282 (by decide)
  obtain ⟨p286,a288⟩ := h286.pos.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 9 site286
  rw [show (0 : Address) + sign_extend (m:=64) (9 : BitVec 12) = 9 from BitVec.zero_add _] at p286 a288
  have h288 := Phase.advance a288 h286 (by decide)
  obtain ⟨p288,a290⟩ := h288.pos.addi e (zero _) (.inl rfl) 13 (valid 13 (by decide)) 0 site288
  rw [show (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = 0 from BitVec.zero_add _] at p288 a290
  have h290 := Phase.advance a290 h288 (by decide)
  obtain ⟨p290,a292⟩ := h290.pos.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 0 site290
  rw [show (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = 0 from BitVec.zero_add _] at p290 a292
  have h292 := Phase.advance a292 h290 (by decide)
  obtain ⟨p292,a296⟩ := h292.pos.addi e (zero _) (.inl rfl) 15 (valid 15 (by decide)) 32 site292
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p292 a296
  have h296 := Phase.advance a296 h292 (by decide)
  obtain ⟨p296,a300⟩ := h296.pos.addi e h296.sp (.inr (valid 2 (by decide))) 16 (valid 16 (by decide)) 240 site296
  have h300 := Phase.advance a300 h296 (by decide)
  have eq : offset base 300 + (-1100 : BitVec 21).signExtend 64 = expandPC base := by
    change base+300+(-1100 : Address) = base-800
    bv_omega
  obtain ⟨p300,pc,ra,f⟩ := h300.pos.call e (-1100) site300 eq (subEven (i:=800) e (by decide))
  refine ⟨_,p276.trans (p278.trans (p282.trans (p286.trans (p288.trans (p290.trans (p292.trans (p296.trans p300))))))),⟨h300.issue f ra,pc,?_⟩⟩
  · apply expandArgs
    · exact (carried a300 (carried a296 (carried a292 (carried a290 (carried a288 (carried a286 (carried a282 (written a278 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a300 (carried a296 (carried a292 (carried a290 (carried a288 (written a286 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a300 (carried a296 (carried a292 (carried a290 (written a288 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a300 (carried a296 (carried a292 (written a290 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a300 (carried a296 (written a292 (by decide)) (by decide)) (by decide)).call (by decide)
    · exact (carried a300 (written a296 (by decide)) (by decide)).call (by decide)
    · exact (written a300 (by decide)).call (by decide)

#print axioms serverExpand

def serverDeriveLog (base : Address) : List Event :=
  [quiet base 304,quiet base 306,quiet base 310]

theorem serverDerive (e : Entry p base s perm)
    (h : Phase p base s t 304 done) (key : keyAt p base s t .server) :
    ∃ u, Path base t (serverDeriveLog base) u ∧ ForDerive p base s u .server 314 done := by
  have h304 := h
  obtain ⟨p304,a306⟩ := h304.pos.addi e h304.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 240 site304
  have h306 := Phase.advance a306 h304 (by decide)
  obtain ⟨p306,a310⟩ := h306.pos.addi e h306.outPtr (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) 48 site306
  have h310 := Phase.advance a310 h306 (by decide)
  have eq : offset base 310 + (-550 : BitVec 21).signExtend 64 = derivePC base := by
    change base+310+(-550 : Address) = base-240
    bv_omega
  obtain ⟨p310,pc,ra,f⟩ := h310.pos.call e (-550) site310 eq (subEven (i:=240) e (by decide))
  refine ⟨_,p304.trans (p306.trans p310),⟨h310.issue f ra,pc,?_,?_⟩⟩
  · apply deriveArgs
    · exact (carried a310 (written a306 (by decide)) (by decide)).call (by decide)
    · exact (written a310 (by decide)).call (by decide)
  · unfold keyAt
    rw [readCall,readSet,readSet]
    exact key

#print axioms serverDerive

end Quic.InitialDerive.RISCV64
