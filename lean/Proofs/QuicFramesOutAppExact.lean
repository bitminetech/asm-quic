import Expected.QuicAppFramesMachine
import Proofs.QuicFramesOutAppInput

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


set_option maxHeartbeats 450000
set_option maxRecDepth 30000
variable {header payload : Nat → Prop} {x y : AppFrames.State}
open Quic.AppFrames (Stream Control control controls source runStream visit)
open Quic.AppFrames.Registered (entry)

structure AppExact (x y : AppFrames.State) : Prop where
  flags : x.flags = y.flags
  pending : x.pending = y.pending
  conn : x.connSent = y.connSent
  gate : x.gate = y.gate
  packet : ∀ i < 160, x.packet i = y.packet i
  wire : x.wire = y.wire
  changed : x.changed = y.changed

theorem AppExact.step (h : AppExact x y) (req : AppFrames.Request) (c : Control) :
    AppExact (control req x c) (control req y c) := by
  have want : c.requested x = c.requested y := by simp only [Control.requested,h.flags,h.pending]
  simp only [AppFrames.control,want,AppFrames.State.room,h.pending,h.flags,h.gate,h.wire]
  split
  · refine ⟨rfl,rfl,h.conn,?_,?_,rfl,h.changed⟩
    · simp only [Control.gate,h.gate]
    · intro i hi
      simp only [Control.packet,h.gate,AddRef.append,h.packet i hi]
  · exact h

theorem AppExact.start (h : AppExact x y) (req : AppFrames.Request) :
    AppExact (controls req x) (controls req y) :=
  ((((h.step req .done).step req .response).step req .retire).step req .data).step req .streams

theorem AppExact.walk (h : AppExact x y) (g : Geometry p b)
    (loans : Loans b (wordAt orig) header payload) (keep : ArenaStable b orig t)
    (req : AppFrames.Request) (arena : req.arena = b.q.arena)
    (xs : List Slot) (sub : xs ⊆ b.slots) :
    AppExact ((xs.map (entry (view b (wordAt t) (byteView t)))).foldl (visit req) x)
      ((xs.map (entry (view b (wordAt orig) (byteView orig)))).foldl (visit req) y) := by
  induction xs generalizing x y with
  | nil => exact h
  | cons u us ih =>
    have hit := sub List.mem_cons_self
    have rest : us ⊆ b.slots := fun _ hw => sub (List.mem_cons_of_mem _ hw)
    cases u with
    | unassigned => exact ih h rest
    | assigned src f ls =>
      let a : Stream := ⟨src,view b (wordAt t) (byteView t),f,ls⟩
      let z : Stream := ⟨src,view b (wordAt orig) (byteView orig),f,ls⟩
      have eq : source req x a = source req y z := by
        simp only [source,AppFrames.State.room,a,z,h.conn,h.wire]
      have same : StreamOut.Fixed (runStream req x a) (runStream req y z) := by
        unfold runStream
        rw [eq,h.gate]
        exact StreamOut.fixed_reference _ _ _ _ h.packet
          (loans.frames (job := z) (orig := orig) (m := t) (now := wordAt t)
            g (fun _ _ => rfl) (fun _ _ => rfl) keep hit y req arena)
      apply ih _ rest
      change AppExact (visit req x (.assigned a)) (visit req y (.assigned z))
      refine ⟨h.flags,h.pending,same.conn,same.gate,same.packet,?_,?_⟩
      · change x.wire ++ (runStream req x a).wire = y.wire ++ (runStream req y z).wire
        rw [h.wire,same.wire]
      · funext i
        change (if i = src.slot then some (AppFrames.Update.mk (runStream req x a).flags
            (runStream req x a).losses (runStream req x a).sent) else x.changed i) =
          (if i = src.slot then some (AppFrames.Update.mk (runStream req y z).flags
            (runStream req y z).losses (runStream req y z).sent) else y.changed i)
        rw [same.flags,same.losses,same.sent,h.changed]

theorem DataView.appExact (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (loans : Loans b (wordAt orig) header payload) :
    AppExact (AppFrames.Registered.answer (appBuf p b q r targets) t) (appResult b orig q) := by
  have eq := h.appField g bank (i := 2376) (by decide)
    (by intro x;have := g.space;cases x <;> simp only [Field.index] <;> omega)
    (word := wordAt orig) (now := wordAt t) (fun _ _ => rfl) (fun _ _ => rfl)
  have requestEq : AppFrames.Registered.readRequest (appBuf p b q r targets) t =
      appInput (readRequest b orig) q := by
    rw [readRequest,applicationRequest b orig q ⟨p,r,targets⟩]
    simp only [AppFrames.Registered.readRequest,AppFrames.Registered.request,
      show (appBuf p b q r targets).connection = b.connection from rfl,
      show wordAt t (b.connection+2376) = wordAt orig (b.connection+2376) from eq]
  have initial : AppExact
      (AppFrames.initial q.app.flags q.app.pending q.app.connSent q.app.gate (packetAt b (byteView t)))
      (AppFrames.initial q.app.flags q.app.pending q.app.connSent q.app.gate q.app.packet) := by
    refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
    intro i hi
    exact (congrArg UInt8.toBitVec (bank.record g (regionByte g.record hi))).trans (h.packet i hi)
  let req := appInput (readRequest b orig) q
  have arena : req.arena = b.q.arena := by simp only [req,appInput,readRequest,request]
  have ctl := initial.start req
  change AppExact (AppFrames.reference (AppFrames.Registered.readRequest (appBuf p b q r targets) t)
    (b.slots.map (entry (view b (wordAt t) (byteView t)))) q.app.flags q.app.pending
    q.app.connSent q.app.gate (packetAt b (byteView t)))
    (AppFrames.reference req (b.slots.map (entry (view b (wordAt orig) (byteView orig))))
      q.app.flags q.app.pending q.app.connSent q.app.gate q.app.packet)
  rw [requestEq]
  exact AppExact.walk ctl g loans (h.appStable g bank) req arena b.slots (fun _ hx => hx)

end Quic.FramesOut.Registered
