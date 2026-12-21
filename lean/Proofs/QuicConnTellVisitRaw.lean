import Expected.QuicConnTellVisitCall

namespace Quic.ConnTell.Registered

open Quic.Put24.Contract (Profile)

theorem streamFirst {S : Type} {p : Profile} {cpu : StreamTell.Registered.Engine S}
    {b b' : StreamTell.Registered.Buffers} {a c : StreamTell.Registered.Children S} {s t : S}
    (entry : b.entry = b'.entry) (ret : b.ret = b'.ret) (child : b.child = b'.child)
    (raw : ∀ k u v, a.run k u v → c.run k u v)
    (path : StreamTell.Registered.First cpu p b a s t) :
    StreamTell.Registered.First cpu p b' c s t := by
  induction path with
  | done hit => exact .done (ret ▸ hit)
  | more before step _ ih =>
    refine .more (by rw [← ret];exact before) ?_ ih
    cases step with
    | one pc scope inst =>
      exact .one pc (by unfold StreamTell.Registered.Buffers.code;rw [← entry];exact scope)
        (by rw [← entry];exact inst)
    | child k ok atEntry run =>
      exact .child k ok (by rw [← child];exact atEntry) (raw _ _ _ run)

end Quic.ConnTell.Registered
