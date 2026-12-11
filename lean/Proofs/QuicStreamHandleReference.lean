import Expected.QuicStreamHandleImages
import Reference.QuicHandle
import Reference.QuicStreamHandle

namespace Quic.StreamHandle

theorem result_bridge (table slot : Address) (generation : BitVec 32) :
    result table slot generation = Quic.Handle.result table 352 slot generation := by
  simp [result, Quic.StreamIndex.result, Quic.StreamAt.stride, Quic.Handle.result,
    BitVec.ofNat_add]

theorem linked_callee_bytes (profile : Quic.Put24.Contract.Profile) :
    Linked.calleeImage profile = Quic.Handle.Registered.image profile := by
  cases profile <;> decide +kernel

open Linked in
theorem nested_link (profile : Quic.Put24.Contract.Profile) :
    directCall profile (nestedBytes profile) = true ∧
    entry profile + BitVec.ofNat 64 (calleeCall profile) +
      branchDelta profile (nestedBytes profile) = calleeEntry profile := by
  cases profile <;> decide +kernel

open Linked in
theorem incoming_links (profile : Quic.Put24.Contract.Profile) :
    (incoming profile).length = 5 ∧
    ∀ site ∈ incoming profile, directCall profile site.call = true ∧
      entry profile + BitVec.ofNat 64 site.offset + branchDelta profile site.call = entry profile := by
  cases profile <;> constructor
  all_goals first | decide +kernel | (intro site h; simp only [incoming, List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h | h | h <;> subst site <;> decide +kernel)

end Quic.StreamHandle
