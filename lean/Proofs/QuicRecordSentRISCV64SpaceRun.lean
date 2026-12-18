import Proofs.QuicRecordSentRISCV64SpaceEntry

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.Space.Registered (trace)

def spaceTrace (b : Buffers) :=
  trace .linuxRV (b.spaceBuffers .linuxRV)

theorem spaceKey (e : Loaded load a) (h : SpaceReady a s) :
    (Quic.Space.RISCV64.registered).publicKey a.calls.space ⟨spaceContext e h,s⟩ =
      a.b.spaceBuffers .linuxRV := by

  change Quic.Space.Registered.Public.mk a.calls.space.actualEntry (a.b.request + 16)
    (a.b.locator .linuxRV) (frameBase a.b) (a.calls.space.actualCall + 4) = _
  rw [← e.located.space,spaceCall e.located e.link e.incoming.1,BitVec.add_assoc]
  have stack : frameBase a.b = a.b.childSP .linuxRV := by
    change frameBase a.b = frameBase a.b - 0
    bv_omega
  rw [stack]
  rfl

theorem runSpace (e : Loaded load a) (h : SpaceReady a s) (cov : coverage) :
    ∃ t, Route engine .linuxRV a.b (children a) [.space (spaceTrace a.b)] s t ∧
      Control a (accountArena a) t ∧ t.regs.get? .PC = some (a.b.entry + 200) ∧
      wordAt (bytes a t) (a.b.locator .linuxRV) = BitVec.ofNat 64 (Space.offset a.x.selected) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by

  let c := spaceContext e h
  have adm := spaceEntry e h
  obtain ⟨⟨ctx,t⟩,path,back,mem,_⟩ := spaceDispatch Quic.Space.RISCV64.registered cov.2.1
    a.calls.space ⟨c,s⟩ e.input.valid adm (spaceWord e h) _ (spaceKey e h)
  obtain ⟨eq,steps,events,fetch⟩ := path
  change ctx = c at eq
  subst ctx
  obtain ⟨ip,keep⟩ := back
  change t.regs.get? .PC = some (a.calls.space.actualCall + 4) at ip
  rw [spaceCall e.located e.link e.incoming.1,BitVec.add_assoc] at ip
  have preserved (r : Register) (hr : Preserved r) : t.regs.get? r = s.regs.get? r := by
    refine keep r ?_ ?_ ?_ ?_
    all_goals intro eq; subst r; rcases hr with no|yes
    all_goals first | exact no (by simp [duringCall, volatileReg, ScratchRegister]) | revert yes; decide
  obtain ⟨control,result⟩ := locatorReturn e h.held preserved (w := BitVec.ofNat 64 (Space.offset a.x.selected)) mem
  have savedFlags : HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
    change t.regs.get? .x20 = _
    rw [keep .x20 (by decide) (by decide) (by decide) (by decide)]
    exact h.savedFlags
  refine ⟨t,.call .space h.pc steps ⟨cov,c,adm,⟨rfl,steps,events,fetch⟩,fun _ => rfl⟩ ?_,
    control,ip,result,savedFlags⟩
  intro u other
  change (Quic.Space.RISCV64.retireSteps 7).run s = .ok true u at other
  have same := steps.symm.trans other
  cases same
  rfl

end Quic.RecordSent.RISCV64
