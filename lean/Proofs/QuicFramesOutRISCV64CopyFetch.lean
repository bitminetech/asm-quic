import Proofs.QuicFramesOutRISCV64CopyAdmit

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Quic.FramesOut.State} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem mappedBytes_eq {f g : LinuxMapping} (a : Baseline.Address) (n : Nat)
    (same : ∀ j < n, f.byteAt (address a j) = g.byteAt (address a j)) :
    mappedBytes f a n = mappedBytes g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simpa [mappedBytes, address] using same 0 (by decide)
    | succ n =>
      simp only [mappedBytes]
      have lower : f.byteAt a = g.byteAt a := by simpa [address] using same 0 (by omega)
      rw [lower, ih (a+1#64)]
      intro j hj
      have eq : address (a+1#64) j = address a (j+1) := by
        unfold address
        rw [BitVec.ofNat_add]
        change a + 1 + BitVec.ofNat 64 j = a + (BitVec.ofNat 64 j + 1)
        bv_omega
      rw [eq]
      exact same (j+1) (by omega)


theorem copy_even (e : Loaded load a) (z : CopyImage a) {i : Nat} (even : i % 2 = 0) :
    Sail.BitVec.access (address (a.b.child .copy) i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := z.aligned
  simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem ordinary_map {m n : LinuxMapping} {v : Address} {w : Nat} {kind}
    (read : OrdinaryRead m t v w kind) (eq : mappedBytes m v w = mappedBytes n v w) :
    OrdinaryRead n t v w kind := by
  obtain ⟨p,tr,rd⟩ := read.mapped
  exact ⟨p,tr,by rw [← eq];exact rd⟩

theorem copy_fetch (e : Loaded load a) (z : CopyImage a) (f : CallFrame a s) (g : CallFrame a t)
    {off : Nat} (site : off ∈ Quic.Copy.RISCV64.sites) :
    InitialFetchGranules (mapping a s) t (address (a.b.child .copy) off)
      (Quic.Copy.RISCV64.halfword off) (Quic.Copy.RISCV64.halfword (off+2)) := by
  have fetch := z.fetch t g.platform off site
  have bound : off + 4 ≤ 52 := by
    exact of_decide_eq_true ((List.all_eq_true.mp (show Quic.Copy.RISCV64.sites.all (fun i => decide (i + 4 ≤ 52)) = true by decide)) off site)
  have same (i : Nat) (hi : i < 52) :
      (mapping a t).byteAt (address (a.b.child .copy) i) = (mapping a s).byteAt (address (a.b.child .copy) i) := by
    have hit := z.protectedCode _ (Quic.HeapAlloc.Registered.offset_in z.valid
      (a := a.b.child .copy) (w := 52) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)
    change mappedRead a.physical t _ = mappedRead a.physical s _
    unfold mappedRead address
    rw [← g.ram _ hit,← f.ram _ hit]
  have equal (d w : Nat) (fit : d+w ≤ 52) :
      mappedBytes (mapping a t) (address (a.b.child .copy) d) w =
      mappedBytes (mapping a s) (address (a.b.child .copy) d) w := by
    apply mappedBytes_eq
    intro i hi
    rw [show address (address (a.b.child .copy) d) i = address (a.b.child .copy) (d + i) by
      simp only [address,BitVec.ofNat_add,BitVec.add_assoc]]
    exact same _ (by omega)
  refine ⟨fun h => ?_,fun h => ?_,fun h z => ?_⟩
  · obtain ⟨rd,word⟩ := fetch.word h
    exact ⟨ordinary_map rd (equal off 4 bound),(equal off 4 bound).symm.trans word⟩
  · obtain ⟨rd,word⟩ := fetch.low h
    have eq := equal off 2 (by omega)
    exact ⟨ordinary_map rd eq,eq.symm.trans word⟩
  · obtain ⟨rd,word⟩ := fetch.upper h z
    have eq := equal (off+2) 2 (by omega)
    rw [show address (a.b.child .copy) (off+2) = address (a.b.child .copy) off + 2#64 by
      rw [address,BitVec.ofNat_add,← BitVec.add_assoc];rfl] at eq
    exact ⟨ordinary_map rd eq,eq.symm.trans word⟩

theorem copy_live (e : Loaded load a) (z : CopyImage a) (f : CallFrame a s) (g : CallFrame a t)
    {off : Nat} (site : off ∈ Quic.Copy.RISCV64.sites)
    (pc : t.regs.get? .PC = some (address (a.b.child .copy) off)) :
    Quic.Copy.RISCV64.Live (mapping a s) t (address (a.b.child .copy) off) off := by
  obtain ⟨misa,super,mach,user,_⟩ := e.live t g.platform
  refine ⟨pc,copy_even e z ?_,misa,super,mach,user,copy_fetch e z f g site⟩
  exact of_decide_eq_true ((List.all_eq_true.mp (show Quic.Copy.RISCV64.sites.all (fun i => decide (i % 2 = 0)) = true by decide)) off site)

end Quic.FramesOut.RISCV64
