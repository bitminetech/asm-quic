import Reference.QuicShellReceive

namespace Quic.ShellReceive

theorem Datagram.bounds (d : Datagram) :
    64 + d.payload.length ≤ d.size ∧ d.size ≤ 2112 ∧ d.size % 8 = 0 ∧
    d.size < 64 + d.payload.length + 8 := by
  have := d.fits
  unfold size
  omega

theorem Datagram.positive (d : Datagram) : 64 ≤ d.size := by
  have := d.bounds
  omega

theorem drain_bound (extent : Nat) (replies : Replies) (call socket off : Nat)
    (fds : List Word) (fit : off ≤ extent) :
    let xs := drain extent replies call socket off fds
    off + growth xs ≤ extent ∧ growth xs % 8 = 0 ∧
    xs.length ≤ (extent-off)/64 + fds.length := by
  induction call, socket, off, fds using drain.induct extent replies with
  | case1 => simp [drain,growth,fit]
  | case2 _ _ _ _ _ h hr ih =>
    rw [drain]
    simp only [h,↓reduceDIte,hr,growth,Attempt.bytes,List.length_cons]
    have := ih fit
    omega
  | case3 _ _ _ _ _ h d hr ih =>
    rw [drain]
    simp only [h,↓reduceDIte,hr,growth,Attempt.bytes,List.length_cons]
    have b := d.bounds
    have t := ih (by omega)
    simp only [List.length_cons] at t
    omega
  | case4 _ _ _ _ _ h => simp [drain,h,growth,fit]

theorem result_bound {w : Input} {os extent} (ok : w.Valid os extent) (replies : Replies) :
    w.offset + (result extent w replies).2 ≤ extent ∧ (result extent w replies).2 % 8 = 0 ∧
    (attempts extent w replies).length ≤ (extent - (w.offset+w.used))/64 + 4 := by
  obtain ⟨count,_,_,_,_,aligned,fit⟩ := ok
  have h := drain_bound extent replies 0 0 (w.offset+w.used) w.sockets fit
  simp only [result,attempts]
  omega

end Quic.ShellReceive
