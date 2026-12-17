import Proofs.QuicShellSendPlan

namespace Quic.ShellUDP.Send
open Quic.ShellSend (Input Row occupied requests)
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key} {m : Model a}

theorem iterationBound (g : Geometry .send a p) {fds : List Word} (count : fds.length ≤ 4)
    (off : Nat) (r : Row) (valid : r.Valid) (fits : off + r.size ≤ p.extent) :
    Bound a p (iteration a p off (choice (platform a) fds r)) 48 := by
  obtain ⟨lo,_,details⟩ := valid
  have pre := (testBound g).append (headerBound g off (by omega))
  unfold iteration choice
  cases h : r.body with
  | other k => exact (pre.append (Bound.nil (n := 0))).weaken (by decide)
  | send d =>
    rw [h] at details
    have size : 64 + d.payload.length ≤ r.size := details.1
    have sock := socketBound g off (by omega)
    dsimp only
    cases hit : fds[d.socket.toNat]? with
    | none => exact (pre.append sock).weaken (by decide)
    | some fd =>
      have idx : d.socket.toNat < fds.length := by
        by_cases lt : d.socket.toNat < fds.length
        · exact lt
        rw [List.getElem?_eq_none (by omega)] at hit
        contradiction
      have child : Bound a p [.native none .adapter (.encode off d.peer.family)] 1 :=
        ⟨by simp [Action.safe],by simp⟩
      have enc := (sock.append (encodeBound g d.socket.toNat (by omega))).append child
      have args := enc.append (payloadBound g off (by omega))
      have call := args.append (providerBound g (.sendto off (ShellSend.request (platform a) fd d)))
      exact (pre.append (call.append (backBound g))).weaken (by decide)

theorem loopBound (g : Geometry .send a p) {fds : List Word} (count : fds.length ≤ 4)
    (off : Nat) (rs : List Row) (valid : ∀ r ∈ rs, r.Valid)
    (fits : off + occupied rs ≤ p.extent) :
    Bound a p (loop a p off (rs.map fun r => (r.size,choice (platform a) fds r)))
      (18 + 48 * rs.length) := by
  induction rs generalizing off with
  | nil => exact (testBound g).append (finishBound g)
  | cons r rs ih =>
    rw [occupied] at fits
    have head := iterationBound g count off r (valid r (.head _)) (by omega)
    have tail := ih (off+r.size) (fun x hx => valid x (.tail _ hx)) (by omega)
    exact (head.append tail).weaken (by simp only [List.length_cons]; omega)

theorem within (eq : m.plan = plan a) (g : Geometry .send a p) {w : Input}
    (ok : w.Valid (platform a) p.extent) : m.Within p w := by
  obtain ⟨count,_,_,lo,_,fits,valid⟩ := ok
  have path := (beginBound g (by omega)).append (loopBound g count w.offset w.rows valid fits)
  have bound : Bound a p (m.actions p w) (19 + (18 + 48 * w.rows.length)) := by
    unfold Model.actions
    rw [eq]
    exact path
  refine ⟨g,bound.safe,?_⟩
  have h := bound.length
  have k := ShellSend.request_bound (platform a) w
  omega

end Quic.ShellUDP.Send
