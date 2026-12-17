import Reference.QuicShellSend

namespace Quic.ShellSend

theorem request_bound (os : ShellSockaddr.OS) (w : Input) :
    (requests os w).length ≤ w.rows.length := List.length_filterMap_le _ _

theorem occupied_bound (rs : List Row) (h : ∀ r ∈ rs, r.Valid) :
    16 * rs.length ≤ occupied rs ∧ occupied rs % 8 = 0 := by
  induction rs with
  | nil => exact ⟨by decide,by decide⟩
  | cons r rs ih =>
    have row := h r (.head _)
    have tail := ih fun x hx => h x (.tail _ hx)
    simp only [occupied,List.length_cons]
    obtain ⟨size,aligned,_⟩ := row
    omega

theorem work_bound {os extent} {w : Input} (h : w.Valid os extent) :
    24 + 16 * w.rows.length ≤ extent := by
  obtain ⟨_,_,_,lo,_,fits,valid⟩ := h
  have le := (occupied_bound w.rows valid).1
  omega

end Quic.ShellSend
