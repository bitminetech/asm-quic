import Proofs.QuicOnOpenStreamRISCV64IDMemory
import Proofs.QuicAssignIDsRISCV64Data

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem fixed_fetch {pc : Address} {lo hi : BitVec 16} {m n : LinuxMapping}
    (x : InitialFetchGranules m s pc lo hi) (y : InitialFetchGranules n t pc lo hi) :
    InitialFetchGranules m t pc lo hi := by
  constructor
  · intro align
    obtain ⟨⟨p,addr,mem⟩,ok⟩ := y.word align
    rw [ok,← (x.word align).2] at mem
    exact ⟨⟨p,addr,mem⟩,(x.word align).2⟩
  · intro align
    obtain ⟨⟨p,addr,mem⟩,ok⟩ := y.low align
    rw [ok,← (x.low align).2] at mem
    exact ⟨⟨p,addr,mem⟩,(x.low align).2⟩
  · intro align wide
    obtain ⟨⟨p,addr,mem⟩,ok⟩ := y.upper align wide
    rw [ok,← (x.upper align wide).2] at mem
    exact ⟨⟨p,addr,mem⟩,(x.upper align wide).2⟩

namespace Alignment
open Quic.AssignIDs Quic.AssignIDs.RISCV64

theorem idsAligned {l : Load .linuxRV} {s : Guest} (wf : WellFormed s.layout s.input)
    (a : Baseline.Address) (which : a ∈ readAddresses (key l s)) : a.toNat % 8 = 0 := by
  unfold readAddresses at which
  rcases List.mem_append.mp which with fixed | row
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wf.offsetAligned
    · exact data_mod8 _ _ wf.stateAligned (by decide)
    all_goals exact data_mod8 _ _ (connAligned wf) (by decide)
  · obtain ⟨⟨slot, pending⟩, mem, addr⟩ := List.mem_flatMap.mp row
    simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
    rcases addr with rfl | rfl <;>
      exact data_mod8 _ _ (slotAligned wf slot) (by decide)

end Alignment

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {m : Bytes} {i : Nat}

theorem ids_loaded (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    Quic.AssignIDs.RISCV64.Loaded a.calls.assign (idsGuest a s i) := by
  have f := k.held.frame
  have g := e.geometry
  have key := ids_key e k i
  have wf := h.validIDs g e.input.extent
  have identity := e.link.identities.2.2.2.1
  have geo := g.assignGeo e.input.extent i
  have ret : AssignIDs.returnPC a.calls.assign = a.b.entry + 90 := by
    have eq := resume e.link e.located e.incoming.1 .assign
    exact eq
  have base : a.calls.assign.actualEntry = a.b.assign := by
    exact e.located.assign.symm
  have read := fun {q} (hit : q ∈ AssignIDs.readAddresses (assignKey .linuxRV a.b a.x i)) =>
    h.readIDs g e.input.extent e.link e.located e.incoming.1 hit
  have write := fun {q} (hit : q ∈ AssignIDs.writeAddresses (assignKey .linuxRV a.b a.x i)) =>
    h.writeIDs g e.input.extent e.link e.located e.incoming.1 hit
  have lift (u : RAMMachine) (hu : ResidentFrame a.footprint s u) : PlatformFrame a u :=
    (f.1.trans hu).platform
  have live := e.live s f.1.platform
  obtain ⟨status,_,link,bit,_⟩ := e.translation s f.1.platform.regs
  have ok (v : Address) (hit : v ∈ AssignIDs.writeAddresses
      (AssignIDs.RISCV64.key a.calls.assign (idsGuest a s i))) : canWrite a.b v 8 := by
    refine ⟨.inr rfl,Alignment.idsAligned wf v (AssignIDs.RISCV64.writeInRead hit),.inl ?_⟩
    rw [key] at hit
    exact write hit
  refine ⟨identity,by rw [key];exact geo,⟨by simp [idsGuest],by simp [idsGuest]⟩,wf,
    ids_layout e k h,?_,?_,?_,k.state,k.request,live.2.2.2.1,⟨status,link,bit⟩,?_,
    live.1,live.2.1,live.2.2.1,?_,g.child_aligned,?_,trivial,?_,?_,?_,?_,?_,?_⟩
  · rw [base];exact k.pc
  · rw [ret];exact k.link
  · change s.regs.get? .x2 = some (a.b.childSP .linuxRV)
    have eq : a.b.childSP .linuxRV = frameBase a.b := by
      change frameBase a.b - 0 = frameBase a.b
      bv_omega
    rw [eq];exact k.held.sp
  · intro u hu
    obtain ⟨_,mode,_,_,modeOK⟩ := e.translation u
      (fun r hr => (f.1.platform.regs r hr).trans (hu r (fun q => hr (.inl (.inl q)))))
    exact ⟨mode,modeOK⟩
  · rw [base];exact assign_aligned e
  · rw [ret]
    have h := e.alignment
    rw [← e.located.entry] at h
    rw [BitVec.toNat_add,show (90 : Address).toNat = 90 by rfl];omega
  · rw [base]
    exact fun u hu j hj => fixed_fetch (e.assignFetch s f.1.platform j hj) (e.assignFetch u (lift u hu) j hj)
  · intro u hu v hit
    have alg := Alignment.idsAligned wf v hit
    rw [key] at hit
    have can : canRead a.b v 8 := by
      refine ⟨.inr rfl,alg,?_⟩
      exact (read hit).elim (fun r => .inr (.inl r)) (fun r => .inr (.inr (.inr r)))
    have grant := e.reads u (lift u hu) v 8 can
    exact ⟨grant.2.2.1,⟨a.physical v,grant.1,grant.2.1⟩⟩
  · exact fun u hu v hit => e.words u (lift u hu) v (ok v hit)
  · exact fun v hit => e.writeLinear v 8 (ok v hit)
  · intro v hit j hj
    have away := e.writesApart v 8 (ok v hit) j hj
    rw [e.writeLinear v 8 (ok v hit) j hj] at away
    exact away
  · intro v hit q j hj eq
    apply Eq.symm
    apply e.writeInjective v q 8 (ok v hit) j hj
    rw [e.writeLinear v 8 (ok v hit) j hj]
    exact eq.symm

end Quic.OnOpenStream.RISCV64
