import Expected.QuicCidIsBaseline
import Proofs.QuicBytesIsBaseline

namespace Quic.CidIs.Registered

open Quic.Baseline
open Quic.Put24.Contract hiding Event
open Quic.Equal.Registered (Event InsideAccess region timing)

theorem completed {p} (m : Machine p)
    (status : Results m fun _ _ _ t => m.status t = 0)
    (result : Result m) (safe : Safe m) (held : Held m)
    (frame : Results m fun load s _ t => m.frame load s t ∧ m.abi load s t)
    (finite : Finite m) (paired : Paired m Eq)
    (disclosure : Results m fun load s _ t => m.disclosure load s t)
    (effects : NoInteraction m) (transferred : Results m m.transferred)
    (payload : ∀ load s, (m.publicKey load s).q =
      Quic.Equal.address (m.publicKey load s).m payloadOffset) : Equal (requirements m) := by
  have aligned : ∀ load s, m.admitted load s →
      let k := (m.publicKey load s).calleeKey
      k.a.toNat % 8 = 0 ∧ k.b.toNat % 8 = 0 := by
    intro load s entry
    obtain ⟨_, lease⟩ := held load s entry
    refine ⟨lease.spanAligned, ?_⟩
    change (m.publicKey load s).q.toNat % 8 = 0
    rw [payload, Quic.Equal.address, BitVec.toNat_add]
    have extent := lease.extentAligned
    change ((m.publicKey load s).m.toNat + 8) % 2^64 % 8 = 0
    omega
  have loading : LoadPreserved p := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s _ t => m.status t ≠ 0 → m.bytes s = m.bytes t := by
    intro l s tr t h observed failure
    exact False.elim (failure (status l s tr t h observed))
  have publicTiming : ∀ cost, Paired m (fun a b => timing cost a = timing cost b) := by
    intro cost l s tr t l' s' tr' t' h h' ran ran' key
    exact congrArg (timing cost) (paired l s tr t l' s' tr' t' h h' ran ran' key)
  exact ⟨status, status, result, result, rollback, rollback, ⟨safe, held⟩,
    ⟨⟨safe, held⟩, effects⟩, ⟨finite, effects⟩, effects, effects, effects, effects, ⟨transferred, aligned⟩,
    ⟨loading, frame⟩, ⟨⟨safe, held⟩, effects⟩, effects, finite, ⟨finite, effects⟩,
    disclosure, paired, paired, publicTiming, disclosure, publicTiming, effects, ⟨rollback, effects⟩,
    effects, effects⟩

abbrev Chain {State : Type} := @Quic.BytesIs.Registered.Chain State

theorem SafeEvent.noResume {p k e external} (lease : Leases p k external)
    (safe : SafeEvent p k e) : e.pc ≠ k.resume := by
  intro atResume
  rcases safe.2.1 with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · apply lease.callerOutside.1
    rw [← atResume]
    exact ⟨lo, by have := safe.1; omega⟩
  · apply lease.callerOutside.2
    rw [← atResume]
    exact ⟨lo, by have := safe.1; omega⟩

end Quic.CidIs.Registered
