import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutRISCV64GateImage
import Proofs.QuicFramesOutRISCV64GatePermissions

noncomputable section
namespace Quic.FramesOut.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

open MayElicit.RVImage (stack atOffset)

theorem readyGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s ctx) :
    MayElicit.RVImage.ExecutionEntry ring (gateArgs a s) := by
  have g := e.geometry
  have al : (gateBase .linuxRV a.b).toNat % 16 = 0 := by
    have finish := g.gateEnd
    have := g.fp_aligned
    change _ + (64 + 0) = _ at finish
    omega
  have ram := gateRAM h z
  obtain ⟨fixed,target,site⟩ := gateFixed e z
  have pos := (gateBound e z).position e.incoming.1 e.located e.link
  have iso := g.isolate z.binding.code pos.2 (d := 40) (by decide) (by decide)
  have base : stack (gateArgs a s) = gateBase .linuxRV a.b := rfl
  have exec (i : Nat) (hi : i < 136) : a.executable (atOffset i) := by
    rw [atOffset,← fixed]
    exact z.fetch .gate (by simp) _ (offset_in (g.gateValid z.binding.code .gate)
      (a := a.b.child .admission) (includes (Nat.le_refl 136)) hi)
  have entry : MayElicit.RVImage.PrefixEntry (gateArgs a s) := by
    refine ⟨?_,h.sp,(h.returning.trans (congrArg some h.gate_ra.symm)),h.arg0,h.arg1,h.arg2,h.arg3,h.arg4,ram.isa,ram.user,
      ram.supervisor,ram.machine,fun i => exec i (by omega),ram.fetches,?_,ram.writes⟩
    · change s.regs.get? .PC = some (atOffset 0)
      rw [h.pc,fixed];decide
    · intro k mem
      rw [base]
      simp only [MayElicit.RVImage.slots,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      · exact g.lowAligned (d := 48) (by decide) (by decide)
      · exact g.lowAligned (d := 0) (by decide) (by decide)
      · exact g.lowAligned (d := 8) (by decide) (by decide)
      · exact g.lowAligned (d := 16) (by decide) (by decide)
      · exact g.lowAligned (d := 24) (by decide) (by decide)
      · exact g.lowAligned (d := 32) (by decide) (by decide)
  have len : Quic.RingFree.RISCV64.bytes.length ≤ 24 := by decide
  have rg : MayElicit.RVImage.RingGrants ring (gateArgs a s) := by
    refine ⟨entry,target,site,?_,?_,?_,?_,ram.terminalPadding,?_,?_,iso.connAligned,?_,
      iso.connExtent,?_,?_,?_,?_,?_,?_⟩
    · rw [← site]; exact iso.callExtent
    · intro i hi
      have eq : MayElicit.RVCall.pc + 4 + BitVec.ofNat 64 i = atOffset (20 + i) := by
        rw [atOffset,BitVec.ofNat_add,← BitVec.add_assoc];rfl
      rw [eq]; exact exec _ (by omega)
    · rw [base,← site]; exact iso.slotCall
    · rw [← target]; exact iso.ringExtent
    · rw [← target,base];exact iso.slotRing.disjoint
    · rw [base];exact al
    · rw [base];exact iso.slotAligned
    · rw [base];exact iso.slotExtent
    · rw [← target];exact subvalid iso.ringExtent (includes len)
    · intro i hi
      exact e.readable _ (.inl (offset_in g.state g.connRange (Nat.lt_of_lt_of_le hi (by decide))))
    · rw [← target]
      exact fun i hi => z.fetch .ring (by simp) _ (offset_in (g.gateValid z.binding.code .ring)
        (a := ring.actualEntry) (includes (Nat.le_refl 24)) (Nat.lt_of_lt_of_le hi len))
    · rw [base];exact iso.slotConn
    · rw [← target,base];exact fun i j hi hj => iso.slotRing i j hi (Nat.lt_of_lt_of_le hj len)
  refine ⟨rg,ram.ram,ram.slotsApart,?_,g.gateLocalAlign (off := 56) (by decide) (by decide),?_,ram.platform⟩
  · intro v mem
    simp only [MayElicit.RVImage.reads,base,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact g.lowAligned (d := 0) (by decide) (by decide)
    · exact g.lowAligned (d := 8) (by decide) (by decide)
    · exact g.lowAligned (d := 16) (by decide) (by decide)
    · exact g.lowAligned (d := 24) (by decide) (by decide)
    · exact g.lowAligned (d := 32) (by decide) (by decide)
    · exact g.lowAligned (d := 40) (by decide) (by decide)
    all_goals
      apply (g.dataAccess z.binding.code _).2.2
      simp [dataWords,gateArgs]
  · apply halfword_aligned_of_toNat
    have valid : (Quic.Baseline.Region.mk a.b.entry 1012).Valid := g.code
    let d := callOffset (gateCall ctx.c) + 4
    have eq : (a.b.entry + BitVec.ofNat 64 d).toNat = a.b.entry.toNat+d :=
      offset_nat valid (d := d) (w := 1) (by change d+1 ≤ 1012;unfold d;cases ctx.c <;> decide) (by decide)
    rw [h.gate_ra]
    change (a.b.entry + BitVec.ofNat 64 d).toNat % 2 = 0
    rw [eq]
    have := e.aligned
    have : d % 2 = 0 := by unfold d;cases ctx.c <;> decide
    omega

end Quic.FramesOut.RISCV64
