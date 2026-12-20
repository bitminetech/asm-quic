import Proofs.QuicStreamOutWriterChange

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamFrame.Registered (Effect address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q : State} {job : Transfer} {orig m t u : Bytes} {r : StreamFrame.Result}
    {slots : List (Nat × Address)} {i : Nat}

theorem WriterChange.toData (h : WriterChange p b q job r m u) (g : Geometry p b)
    (data : DataView p b orig m q) (result : frameResult b orig q job = r) :
    DataView p b orig u (afterFrame b q job r) := by
  have fixed {v : Address} (hit : inside b.state v 8) : wordAt u v = wordAt m v :=
    sameWord g.state hit (fun _ => h.state g)
  refine ⟨afterWithin data.within result,?_,?_,
    (fixed (g.streamRead (i := 48) (by decide))).trans data.flags,
    (congrArg BitVec.toNat (fixed (g.streamRead (i := 104) (by decide)))).trans data.sent,
    (congrArg BitVec.toNat (fixed (g.connectionRead (i := 2120) (by decide)))).trans data.charged,
    ?_,h.flags g data.packetFlags,h.used g data.used,h.published data.packet,h.wire data.wire,?_⟩
  · intro v clean
    exact (h.outside v clean.2.1 clean.2.2.1 clean.2.2.2.2).trans (data.keep v clean)
  · cases r <;> exact data.base
  · constructor
    · have eq : wordAt u (b.stream+128) = wordAt m (b.stream+128) := fixed (g.streamRead (i := 128) (by decide))
      rw [eq]
      exact data.losses.count
    · intro i hi
      rw [fixed (g.rangeStart hi)]
      exact data.losses.first i hi
    · intro i hi
      rw [fixed (g.rangeStop hi)]
      exact data.losses.stop i hi
  · intro i hi
    exact (h.prior i (by omega)).trans (data.leading i hi)

def SavedAcrossWriter (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d w, (d,w) ∈ slots → d+8 ≤ bodyStart p+64 ∨ bodyStart p+80 ≤ d

theorem requestSafe (p : Profile) (b : Buffers) (q : State) (job : Transfer)
    (safe : SavedAcrossWriter p slots) :
    SavedAcrossWriter p (requestWords p b q job ++ slots) := by
  intro d w mem
  rcases List.mem_append.mp mem with req|saved
  · simp only [requestWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at req
    omega
  · exact safe d w saved

theorem Installed.writerPost (bank : Installed p b m t (requestWords p b q job ++ slots))
    (g : Geometry p b) (safe : SavedAcrossWriter p slots) (data : DataView p b orig m q)
    (h : Effect p (writer b calls layout q job) t u (frameResult b orig q job)) :
    DataView p b orig u (afterFrame b q job (frameResult b orig q job)) ∧
    Installed p b u u (requestWords p b q job ++ slots) := by
  have room := data.within.room
  exact ⟨(bank.writerChange g room h).toData g data rfl,
    fun _ _ => rfl,fun d w mem => bank.afterWriter g room h mem (requestSafe p b q job safe d w mem),
    bank.aligned⟩

theorem Geometry.reportAfter (g : Geometry p b)
    (h : Effect p (writer b calls layout q job) t u r) (ok : r.status = 0) :
    wordAt u (localPtr p b 64) = BitVec.ofNat 64 r.report.1 ∧
    wordAt u (localPtr p b 72) = BitVec.ofNat 64 r.report.2 := by
  have eq : localPtr p b 64 + 8 = localPtr p b 72 := by
    simp only [localPtr,BitVec.add_assoc,BitVec.ofNat_add]
    rfl
  rw [← eq]
  exact h.delivered.report ok

end Quic.StreamOut.Registered
