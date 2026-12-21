import Proofs.QuicFramesOutAppEffect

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

variable {r : Address} {targets : ApplicationTargets}


open Quic.AppFrames (Stream)
variable {header payload : Nat → Prop} {prior : Word}

theorem Loans.original (loans : Loans b prior header payload)
    (g : Geometry p b) (old : Views prior orig) : Loans b (wordAt orig) header payload := by
  refine ⟨?_,loans.headers,loans.payload,loans.crypto,loans.privateCrypto⟩
  intro src flags ls hx k queue base extent
  let job : Stream := ⟨src,view b prior (byteView orig),flags,ls⟩
  exact (loans.borrow g old (now := wordAt orig) (m := orig) (job := job) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (k := k) hx queue base extent).provenance

def appFree (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d ∈ slots.map Prod.fst, d+8 ≤ sharedOffset p ∨ sharedOffset p+40 ≤ d

theorem AppReply.saved (h : AppReply p b q r targets orig t u) (g : Geometry p b)
    (bank : Installed p b m t slots) (room : b.start+q.app.wire.length ≤ 1184)
    (free : appFree p slots) : Installed p b u u slots := by
  refine ⟨fun _ _ => rfl,?_,bank.aligned⟩
  intro d w mem
  obtain ⟨fit,loc,_⟩ := bank.aligned d w mem
  have valid : (Region.mk (cell p b d) 8).Valid := subvalid g.scratch fit
  refine (sameWord valid ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans (bank.value d w mem)
  intro v hit
  have live := submem (Geometry.scratchStack _ _) (submem fit hit)
  refine h.keep v ⟨?_,fun pkt => g.recordStack v pkt live,?_,?_,?_⟩
  · intro z hz h
    exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v
      (submem (g.changedInside (applicationChanges b q ⟨p,r,targets⟩ hz)) h) live
  · exact fun wire => g.wireStack v (submem (g.appWire (r := r) (targets := targets) room) wire) live
  · intro out
    change (scratchAt p b 32).toNat ≤ v.toNat ∧ v.toNat < (scratchAt p b 32).toNat+8 at out
    rw [g.sharedNat (by decide)] at out
    have := free d (List.mem_map.mpr ⟨(d,w),mem,rfl⟩)
    simp only [Region.Contains] at hit
    omega
  · intro stk
    have last := stk.2
    have bound := g.appStackEnd (r := r) (targets := targets) (q := q)
    change v.toNat < ((appBuf p b q r targets).stack p).base.toNat + AppFrames.Registered.writable p at last
    change _ + (AppFrames.Registered.writable p + p.stack) = _ at bound
    have : (cell p b d).toNat ≤ v.toNat := hit.1
    omega

end Quic.FramesOut.Registered
