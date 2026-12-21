import Proofs.QuicStreamTellRISCV64ActionGrant
import Proofs.QuicActionGeometry

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 8000000


variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

open Quic.Action.Registered (expectedReads expectedWrites expectedReads_fit expectedWrites_fit)
open Quic.Action.RISCV64 (aligned)

variable {i : Fin 5} {count n : Nat}
theorem AtAction.establishEntry {kind : Address} (k : AtAction a s i) (e : Loaded load a) (z : ActionImage a)
    (data : ActionData .linuxRV a.b (bytes a s) kind count n) :
    Action.RISCV64.Entry (a.calls (actionSite .linuxRV i)) (actionInput a s) := by
  have g := e.geometry
  have geo := data.geometry g z.span e.located e.link e.incoming.1 i
  obtain ⟨size,offset,_,_,_⟩ := k.words g data
  have key := k.key e data
  have base := (e.located.action i).symm
  have live := e.live s k.frame
  obtain ⟨bits,mode,bitsOK,bit,modeOK⟩ := e.translation s k.frame.regs
  refine ⟨e.link.action i,by rw [key];exact geo,?_,k.link,?_,?_,?_,?_,?_,?_,?_,live.1,
    live.2.1,live.2.2.1,⟨bits,bitsOK,bit⟩,live.2.2.2.1,⟨mode,modeOK⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [base];exact k.pc
  · intro r hr
    have sp : s.regs.get? .x2 = some (childSP .linuxRV a.b) := k.sp
    have act : s.regs.get? .x10 = some a.b.actions := k.actions
    have arg : s.regs.get? .x11 = some (cell .linuxRV a.b (actionArg .linuxRV)) := k.request
    have dst : s.regs.get? .x12 = some (cell .linuxRV a.b (actionOut .linuxRV)) := k.out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp [actionInput,sp,act,arg,dst]
  · rw [base];exact z.aligned
  · rw [key];exact g.nested_aligned
  · change (continuation (a.calls (actionSite .linuxRV i))).toNat % 2 = 0
    have even : ∀ j : Fin 5, callOffset (actionSite .linuxRV j) % 2 = 0 := by decide +kernel
    have h := even i
    have al := e.aligned
    unfold continuation
    rw [e.located.call e.link e.incoming.1,BitVec.toNat_add,BitVec.toNat_add,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,show Quic.Put24.Contract.Profile.linuxRV.callLength = 4 from rfl]
    omega
  · exact e.executable _ (submem (e.located.resume e.link e.incoming.1 g (actionSite .linuxRV i))
      ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.succ_pos 3)⟩)
  · rw [key];exact size
  · rw [key];exact offset
  · rw [base]
    exact fun u hu => z.fetch u (k.platform hu)
  · rw [key]
    intro u hu v n hit
    have grant := e.reads u (k.platform hu) v n (notice_read e geo v n hit).1
    exact ⟨⟨a.physical v,grant.1,grant.2.1⟩,grant.2.2.1⟩
  · rw [key]
    exact fun u hu v hit => e.words u (k.platform hu) v (notice_write e geo hit).1
  · rw [base]
    intro i hi
    exact .inl (z.protectedCode _ (Action.Registered.addressIn z.span.valid hi))
  · rw [key]
    change ∀ v w, _ → _ → ∀ j < w, (actionInput a s).footprint _
    rw [k.foot]
    exact fun v w hit => (notice_read e geo v w hit).2
  · rw [key]
    intro v hit j hj
    rw [k.foot]
    have grant := notice_write e geo hit
    have eq := e.writeLinear v 8 grant.1 j hj
    exact ⟨eq,by rw [← show (actionInput a s).physical (Action.Registered.address v j) =
      Action.Registered.address ((actionInput a s).physical v) j from eq];exact grant.2 j hj⟩
  · rw [key]
    intro v hit q outside j hj eq
    have can := (notice_write e geo hit).1
    have alias := e.writeInjective v q 8 can j hj ((e.writeLinear _ _ can j hj).trans eq.symm)
    subst q
    apply outside
    have fit := expectedWrites_fit geo _ hit
    have valid : (Region.mk v 8).Valid := fit.elim (subvalid geo.listValid) (subvalid geo.resultValid)
    exact offset_in valid (w := 8) (a := v) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj

end Quic.StreamTell.RISCV64
