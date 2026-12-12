import Expected.QuicHeapAllocARM64

namespace Quic.HeapAlloc.ARM64

open Registered

theorem no_interaction {os : OS} {load : Quic.Put24.Contract.Load os.profile}
    {s : Invocation} {t : Arm64.State} {events : List Event}
    (run : (registered os).run load s events t) :
    (registered os).externalActions load events = [] := by
  obtain ⟨steps, ret⟩ := run
  clear ret
  generalize firstEq : s.initial = start at steps
  clear firstEq
  induction steps with
  | nil => rfl
  | @next first _ _ i tail _ _ _ ih =>
    have mem : (observe load.actualEntry i.val first).pc ∈
        (List.range words.length).map (fun j => load.actualEntry + BitVec.ofNat 64 (j * 4)) := by
      apply List.mem_map.mpr
      exact ⟨i.val, List.mem_range.mpr i.isLt, by simp [observe, Nat.mul_comm]⟩
    simp only [registered] at ⊢ ih
    rw [List.filterMap_cons, if_pos mem]
    exact ih

end Quic.HeapAlloc.ARM64
