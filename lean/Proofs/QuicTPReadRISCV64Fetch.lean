import Proofs.QuicTPReadRISCV64Coverage
import Proofs.QuicTPReadRISCV64Engine
import Proofs.QuicTPReadSite

noncomputable section
namespace Quic.TPRead.RISCV64

open Quic.Baseline (Region)
open Quic.TPRead.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (halfword (off+2) ++ halfword off)

theorem decode_image (s : RAMMachine) {off : Nat} (site : off ∈ rvSites)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (mul : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s) :
    ∃ op, (decodeAt off).run s = .ok op s ∧ supported op = true := by
  have h := (decoded s zca cfi mul zmmul site).1
  unfold decodeAt
  cases eq : isRVC (halfword off) <;>
    simp only [eq,encoding,if_true,Bool.false_eq_true,if_false,Accepted] at h ⊢ <;> exact h

theorem wrapperAt {p : Buffers} {s after t : RAMMachine} {off : Nat} {es}
    {mapping : LinuxMapping}
    (geo : Geometry .linuxRV p) (align : p.entry.toNat % 2 = 0)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (p.entry + BitVec.ofNat 64 off))
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (op : instruction) (dec : (decodeAt off).run s = .ok op s)
    (grant : InitialFetchGranules mapping s (p.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))) (next : Address)
    (effect : (executeLeaf op).run
      (put s .nextPC (p.entry + BitVec.ofNat 64 off + BitVec.ofNat 64 (instructionWidth off))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next)
    (tail : Path engine .linuxRV p es (put after .PC next) t) :
    Path engine .linuxRV p (observe (p.entry + BitVec.ofNat 64 off) off s :: es) s t := by
  let address := p.entry + BitVec.ofNat 64 off
  have small : off + 4 ≤ 1088 := (coverage off site).2.2
  refine .cons pc (geo.site (d := off) ?_)
    ⟨?_, address, pc, ?_⟩ tail
  · change off < 1088
    omega
  · have even : address.toNat % 2 = 0 := by
      have := (coverage off site).2.1
      simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have f := fetch_from_mapping address (halfword off) (halfword (off+2))
      pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩
    unfold decodeAt at dec
    cases c : isRVC (halfword off)
    · simp only [c, Bool.false_eq_true, if_false] at f dec
      simp only [instructionWidth, c, Bool.false_eq_true, if_false] at effect
      exact retire_base executeLeaf _ _ _ next pc f dec effect atNext
    · simp only [c, if_true] at f dec
      simp only [instructionWidth, c, if_true] at effect
      exact retire_compressed executeLeaf _ _ _ next pc f dec effect atNext
  · change observe address off s = observe address (address - p.entry).toNat s
    unfold address
    rw [site_offset (by omega)]

end Quic.TPRead.RISCV64
