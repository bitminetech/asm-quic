import Proofs.QuicFramesOutPendingGeometry
import Proofs.QuicFramesOutPendingKey
import Proofs.QuicAppPendingBaseline

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.Expected.AppPending.Baseline (Public PublicSlot PublicConnection Arguments publicInputs)
open Quic.Expected.AppPending (read64 slotAddress)
open Quic.AppFrames.Registered (head entry)
variable {w : Word} {r : Address}



open Quic.Expected.AppPending.Baseline (Model requirements TracePublic Allowed stepBound)
open Quic.Put24.Contract (Load)
open Quic.AppPending.Baseline (readOwnOutput portableOutput)

def pendingWitness (cpu : Model p) (key : Public) (es : PendingLog) :=
  ∃ l args indices s t, cpu.entry l args indices s ∧ cpu.run l s es t ∧
    cpu.key l args indices s = key ∧ indices.length = key.indices.length

/-- The public key determines the log of every matching live run. The
    fallback is unreachable for a key obtained at an admitted call. -/
noncomputable def pendingTrace (cpu : Model p) (key : Public) : PendingLog := by
  classical
  exact if h : ∃ es, pendingWitness cpu key es then Classical.choose h else []

theorem pendingTraceBound {cpu : Model p} (eq : Equal (requirements cpu))
    (key : Public) : (pendingTrace cpu key).length ≤ stepBound p key.indices.length := by
  unfold pendingTrace
  split
  next valid =>
    obtain ⟨l,args,indices,s,t,entry,run,_,len⟩ := Classical.choose_spec valid
    rw [← len]
    exact eq.terminationAndBounds.2 l args indices s _ t entry run
  next => exact Nat.zero_le _

theorem pendingTraceEq {cpu : Model p} (eq : Equal (requirements cpu))
    {key : Public} {es : PendingLog} (observed : pendingWitness cpu key es) :
    es = pendingTrace cpu key := by
  have valid : ∃ es, pendingWitness cpu key es := ⟨es,observed⟩
  rw [pendingTrace,dif_pos valid]
  obtain ⟨l,args,indices,s,t,entry,run,left,_⟩ := observed
  obtain ⟨d,other,slots,u,v,otherEntry,ran,right,_⟩ := Classical.choose_spec valid
  exact eq.publicControlAndAddresses l args indices s es t d other slots u _ v
    entry otherEntry run ran (left.trans right.symm)

theorem pendingRun {cpu : Model p} (eq : Equal (requirements cpu))
    {l : Load p} {args : Arguments} {indices : List Address} {s : cpu.State}
    {key : Public} (entry : cpu.entry l args indices s) (same : cpu.key l args indices s = key)
    (size : indices.length = key.indices.length) :
    ∃ t, cpu.run l s (pendingTrace cpu key) t ∧ cpu.abi l s t ∧ cpu.effects s t ∧
      cpu.permissions s t ∧ (∀ v, ¬ args.outputRegion.Contains v → cpu.bytes t v = cpu.bytes s v) ∧
      (∀ e ∈ pendingTrace cpu key, Quic.Expected.AppPending.Baseline.Allowed p (cpu.key l args indices s) e) ∧
      read64 (cpu.bytes t) args.output =
        Expected.AppPending.expected (cpu.bytes s) args.state args.offset args.selector indices := by
  obtain ⟨es,t,run⟩ := eq.terminationAndBounds.1 l args indices s entry
  have log := pendingTraceEq (key := key) (es := es) eq ⟨l,args,indices,s,t,entry,run,same,size⟩
  rw [← log]
  obtain ⟨⟨permission,frame⟩,scope⟩ := eq.memoryBounds l args indices s es t entry run
  refine ⟨t,run,eq.callingConvention.2 _ _ _ _ _ _ entry run,
    eq.interactionReference _ _ _ _ _ _ entry run,permission,frame,scope,?_⟩
  rw [(eq.referenceOutput _ _ _ _ _ _ entry run).2,readOwnOutput]

def pendingValue (b : Buffers) (m : Bytes) : Address :=
  if piggyback (readRequest b m) (initial b (byteView m)) then 1 else 0

theorem pendingValueEq (h : Inputs b w) (m : Bytes)
    {mem : Byte} {base stop sp : Address}
    (key : publicInputs base stop sp (pendingArgs p b) mem (b.slots.map pendingIndex) =
      pendingKey p b r w) :
    Expected.AppPending.expected mem (pendingArgs p b).state (pendingArgs p b).offset
      (pendingArgs p b).selector (b.slots.map pendingIndex) = pendingValue b m := by
  rw [portableOutput mem base stop sp,key,pendingAnswer p r m h]
  rfl

end Quic.FramesOut.Registered
