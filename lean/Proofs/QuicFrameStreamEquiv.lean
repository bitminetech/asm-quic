import Expected.QuicFrameStreamMachine

namespace Quic.FrameStream

open Quic.Put24.Contract (Profile)

/- Only execution addresses and the raw child transition relations are
observed by First. Changes to data slices and trace witnesses are inert. -/

section
open Quic.SegmentAdd.Registered
variable {S : Type} {p : Profile} {cpu : Engine S} {b d : Buffers}
    {c f : Children S} {s t : S}

theorem segmentForward (entry : b.entry = d.entry) (stop : b.ret = d.ret)
    (dest : ∀ k, b.child k = d.child k)
    (child : ∀ k u v, c.run k u v → f.run k u v)
    (z : First cpu p b c s t) : First cpu p d f s t := by
  induction z with
  | done h => exact .done (by rwa [← stop])
  | more h step _ ih =>
    refine .more (by rwa [← stop]) ?_ ih
    cases step with
    | one pc whereAt fetch =>
      have code : b.code p = d.code p := by unfold Buffers.code; rw [entry]
      exact .one pc (code ▸ whereAt) (by rwa [← entry])
    | child k pc call => exact .child k (by rwa [← dest]) (child k _ _ call)

theorem segmentEquiv (entry : b.entry = d.entry) (stop : b.ret = d.ret)
    (dest : ∀ k, b.child k = d.child k)
    (child : ∀ k u v, c.run k u v ↔ f.run k u v) :
    First cpu p b c s t ↔ First cpu p d f s t :=
  ⟨segmentForward entry stop dest (fun k u v => (child k u v).mp),
   segmentForward entry.symm stop.symm (fun k => (dest k).symm) (fun k u v => (child k u v).mpr)⟩

end

section
open Quic.PeerStream.Registered
variable {S : Type} {p : Profile} {cpu : Engine S} {b d : Buffers}
    {c f : Children S} {s t : S}

theorem peerForward (entry : b.entry = d.entry) (stop : b.ret = d.ret)
    (dest : ∀ k, b.child k = d.child k)
    (child : ∀ k u v, c.run k u v → f.run k u v)
    (z : First cpu p b c s t) : First cpu p d f s t := by
  induction z with
  | done h => exact .done (by rwa [← stop])
  | more h step _ ih =>
    refine .more (by rwa [← stop]) ?_ ih
    cases step with
    | one pc whereAt fetch =>
      have code : b.code p = d.code p := by unfold Buffers.code; rw [entry]
      exact .one pc (code ▸ whereAt) (by rwa [← entry])
    | child k pc call => exact .child k (by rwa [← dest]) (child k _ _ call)

theorem peerEquiv (entry : b.entry = d.entry) (stop : b.ret = d.ret)
    (dest : ∀ k, b.child k = d.child k)
    (child : ∀ k u v, c.run k u v ↔ f.run k u v) :
    First cpu p b c s t ↔ First cpu p d f s t :=
  ⟨peerForward entry stop dest (fun k u v => (child k u v).mp),
   peerForward entry.symm stop.symm (fun k => (dest k).symm) (fun k u v => (child k u v).mpr)⟩

end

section
open Quic.OnStreamFrame.Registered
variable {S : Type} {p : Profile} {cpu : Engine S} {b d : Buffers}
    {c f : Children S} {s t : S}

theorem receiverForward (entry : b.entry = d.entry) (stop : b.ret = d.ret)
    (dest : ∀ k, b.child k = d.child k)
    (child : ∀ k u v, c.run k u v → f.run k u v)
    (z : First cpu p b c s t) : First cpu p d f s t := by
  induction z with
  | done h => exact .done (by rwa [← stop])
  | more h step _ ih =>
    refine .more (by rwa [← stop]) ?_ ih
    cases step with
    | one pc whereAt fetch =>
      have code : b.code p = d.code p := by unfold Buffers.code; rw [entry]
      exact .one pc (code ▸ whereAt) (by rwa [← entry])
    | child k pc call => exact .child k (by rwa [← dest]) (child k _ _ call)

theorem receiverEquiv (entry : b.entry = d.entry) (stop : b.ret = d.ret)
    (dest : ∀ k, b.child k = d.child k)
    (child : ∀ k u v, c.run k u v ↔ f.run k u v) :
    First cpu p b c s t ↔ First cpu p d f s t :=
  ⟨receiverForward entry stop dest (fun k u v => (child k u v).mp),
   receiverForward entry.symm stop.symm (fun k => (dest k).symm) (fun k u v => (child k u v).mpr)⟩

end

end Quic.FrameStream
