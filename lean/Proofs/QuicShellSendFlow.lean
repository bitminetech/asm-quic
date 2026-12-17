import Proofs.QuicShellSendBounds

namespace Quic.ShellUDP.Send
open Quic.Put24.Contract (Load Profile)
open Quic.ShellSend (Input Packet Row occupied request)

variable {a : Profile} (m : Model a) (p : Key) (s : m.CPU) (w : Input)

def Block (c : Query) (xs : List Action) (next : m.CPU → Prop) :=
  ∀ cs ys post, (∀ t, next t → Executes (m.engine p) p.ret t cs ys post) →
    Executes (m.engine p) p.ret s (c :: cs) (xs ++ ys) post

structure Points (S : Type) where
  cursor : Nat → S → Prop
  selected : Nat → Nat → S → Prop
  found : Nat → Nat → Word → Word → S → Prop
  encoded : Nat → Nat → Word → Packet → S → Prop
  sent : Nat → S → Prop

def stop (w : Input) := w.offset + occupied w.rows

structure Flow (v : Points m.CPU) : Prop where
  start : ∃ t, Segment (m.engine p) p.ret s (beginPlan p a) t ∧ v.cursor w.offset t
  finish : ∀ u, v.cursor (stop w) u →
    Executes (m.engine p) p.ret u [] (testPlan p a ++ finishPlan p a) (m.Post p s w)
  header : ∀ off (r : Row) u, v.cursor off u → off + r.size ≤ stop w → r.Valid →
    RowAt (m.reader s) (plus p.list off) r →
    ∃ t, Segment (m.engine p) p.ret u (testPlan p a ++ headerPlan p off a) t ∧
      match r.body with
      | .other _ => v.cursor (off+r.size) t
      | .send _ => v.selected off (off+r.size) t
  socket : ∀ off next (d : Packet) u, v.selected off next u → off + 64 + d.payload.length ≤ next →
    next ≤ stop w → PacketAt (m.reader s) (plus p.list off) d →
    ∃ t, Segment (m.engine p) p.ret u (socketPlan p off a) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => v.cursor next t
      | some fd => v.found off next d.socket fd t
  encode : ∀ off next (d : Packet) fd u, v.found off next d.socket fd u → off + 64 + d.payload.length ≤ next →
    next ≤ stop w → PacketAt (m.reader s) (plus p.list off) d →
    w.sockets[d.socket.toNat]? = some fd →
    Block m p u (.encode off d.peer.family)
      (encodePlan p d.socket.toNat a ++ [.native none .adapter (.encode off d.peer.family)])
      (v.encoded off next fd d)
  send : ∀ off next (d : Packet) fd u, v.encoded off next fd d u → d.payload.length < 2^31 → off + 64 + d.payload.length ≤ next →
    next ≤ stop w → PacketAt (m.reader s) (plus p.list off) d →
    w.sockets[d.socket.toNat]? = some fd →
    let q := Query.sendto off (request (platform a) fd d)
    Block m p u q (payloadPlan p off a ++ providerPlan p q a) (v.sent next)
  back : ∀ next u, v.sent next u →
    ∃ t, Segment (m.engine p) p.ret u (backPlan p a) t ∧ v.cursor next t

variable {m p s w} {v : Points m.CPU}

theorem Flow.walk (f : Flow m p s w v) (off : Nat) (rs : List Row) (u : m.CPU)
    (atRow : v.cursor off u) (room : off + occupied rs = stop w)
    (valid : ∀ r ∈ rs, r.Valid) (mem : Rows (m.reader s) p off rs) :
    Executes (m.engine p) p.ret u (script (platform a) w.sockets off rs)
      (loop a p off (rs.map fun r => (r.size, choice (platform a) w.sockets r))) (m.Post p s w) := by
  induction rs generalizing u off with
  | nil =>
    rw [occupied,Nat.add_zero] at room
    rw [room] at atRow
    exact f.finish u atRow
  | cons r rs ih =>
    rw [Rows] at mem
    rw [occupied] at room
    have ok := valid r (.head _)
    have fits : off + r.size ≤ stop w := by omega
    have rest := ih (off+r.size)
    have tail := fun t h => rest t h (by omega) (fun x hx => valid x (.tail _ hx)) mem.2
    obtain ⟨t,hd,next⟩ := f.header off r u atRow fits ok mem.1
    rw [script,List.map_cons,loop,iteration.eq_def,List.append_assoc (testPlan p a ++ headerPlan p off a)]
    refine hd.thenRun ?_
    unfold calls choice
    cases body : r.body with
    | other k =>
      rw [body] at next
      exact tail t next
    | send d =>
      rw [body] at next
      have pk := mem.1.send d body
      have small : d.payload.length < 2^31 := by
        have layout := ok.2.2
        rw [body] at layout
        exact layout.2
      have size : off + 64 + d.payload.length ≤ off + r.size := by
        obtain ⟨_,_,layout⟩ := ok
        rw [body] at layout
        have : 64 + d.payload.length ≤ r.size := layout.1
        omega
      obtain ⟨z,sock,found⟩ := f.socket _ _ d t next size fits pk
      dsimp only
      cases hit : w.sockets[d.socket.toNat]? with
      | none =>
        rw [hit] at found
        exact sock.thenRun (tail z found)
      | some fd =>
        rw [hit] at found
        dsimp only
        simp only [List.append_assoc,List.cons_append,List.nil_append]
        refine sock.thenRun ?_
        have enc := f.encode _ _ d fd z found size fits pk hit
        let cs := script (platform a) w.sockets (off+r.size) rs
        let xs := loop a p (off+r.size) (rs.map fun r => (r.size,choice (platform a) w.sockets r))
        let q := Query.sendto off (request (platform a) fd d)
        have run := enc (q :: cs)
          ((payloadPlan p off a ++ providerPlan p q a) ++ (backPlan p a ++ xs)) (m.Post p s w) (by
            intro u ready
            apply f.send _ _ d fd u ready small size fits pk hit cs (backPlan p a ++ xs)
            intro y sent
            obtain ⟨z,step,atNext⟩ := f.back _ y sent
            exact step.thenRun (tail z atNext))
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using run

theorem Flow.total (eq : m.plan = plan a)
    (make : ∀ l p s w, m.loaded l p s → Inputs (platform a) (m.reader s) p w →
      Geometry .send a p ∧ ∃ v, Flow m p s w v) : m.Total := by
  intro l p s w entry
  obtain ⟨g,v,f⟩ := make l p s w entry.1 entry.2
  refine ⟨within eq g entry.2.valid,?_⟩
  obtain ⟨u,run,ready⟩ := f.start
  unfold Model.actions
  rw [eq]
  exact run.thenRun (f.walk w.offset w.rows u ready rfl entry.2.valid.2.2.2.2.2.2 entry.2.entries)

end Quic.ShellUDP.Send
