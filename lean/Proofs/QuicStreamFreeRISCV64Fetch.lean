import Proofs.QuicStreamFreeRISCV64Scalar
import Proofs.QuicStreamFreeRISCV64Engine
import Proofs.QuicStreamFreeSite

noncomputable section
namespace Quic.StreamFree.RISCV64

open Quic.Baseline (Region)
open Quic.StreamFree.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4
def executeLeaf (ins : instruction) := Quic.HeapFree.RISCV64.executeLeaf (expand ins)

theorem site_bound {off : Nat} (h : off ∈ rvSites) : off < 238 := by
  have checked : ∀ k ∈ rvSites, k < 238 := by decide +kernel
  exact checked off h

theorem site_even {off : Nat} (h : off ∈ rvSites) : off % 2 = 0 := by
  have checked : ∀ k ∈ rvSites, k % 2 = 0 := by decide +kernel
  exact checked off h

theorem wrapperAt {p : Buffers} {s after t : RAMMachine} {off : Nat} {es}
    {check : Part → RAMMachine → Prop} {mapping : LinuxMapping}
    (geo : Geometry .linuxRV p) (align : p.entry.toNat % 2 = 0)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (p.entry + BitVec.ofNat 64 off))
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (grant : InitialFetchGranules mapping s (p.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))) (next : Address)
    (effect : (executeLeaf (instructionAt off)).run
      (put s .nextPC (p.entry + BitVec.ofNat 64 off + BitVec.ofNat 64 (instructionWidth off))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) (ok : check .wrapper s)
    (tail : Path engine .linuxRV p check es (put after .PC next) t) :
    Path engine .linuxRV p check (observe (p.entry + BitVec.ofNat 64 off) off s :: es) s t := by
  let address := p.entry + BitVec.ofNat 64 off
  have small := site_bound site
  refine .cons (part := .wrapper) pc (geo.site .wrapper (d := off) ?_)
    ⟨?_, address, pc, ?_⟩ ok tail
  · change off < 240
    omega
  · have even : address.toNat % 2 = 0 := by
      have := site_even site
      simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have f := fetch_from_mapping address (halfword off) (halfword (off+2))
      pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩
    have dec := decode_image s off site compressed landing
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

end Quic.StreamFree.RISCV64
