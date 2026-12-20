import Proofs.QuicStreamFrame

namespace Quic.StreamFrame

/-- Public frame metadata fixes the header and payload length. The two
    transmitted payloads can differ in every byte. -/
inductive SameOutput (q : Request) : Result → Result → Prop where
  | deferred : SameOutput q .deferred .deferred
  | invalid : SameOutput q .invalid .invalid
  | tooSmall : SameOutput q .tooSmall .tooSmall
  | sent (h : representable q) (xs ys : List UInt8)
      (left : xs.length = (plan q h).count) (right : ys.length = (plan q h).count) :
      SameOutput q (.sent (plan q h) (header q h (plan q h) ++ xs))
        (.sent (plan q h) (header q h (plan q h) ++ ys))

private theorem copy_pair (r : StreamRead.Request) (queue : StreamRead.Queue)
    (md : Nat → StreamRead.Chunk) (a b : Nat → UInt8) :
    (∃ xs ys, StreamRead.reference r queue md a = .copied xs ∧
      StreamRead.reference r queue md b = .copied ys) ∨
    (StreamRead.reference r queue md a = .bufferTooSmall ∧
      StreamRead.reference r queue md b = .bufferTooSmall) ∨
    (StreamRead.reference r queue md a = .invalidArgument ∧
      StreamRead.reference r queue md b = .invalidArgument) := by
  unfold StreamRead.reference
  split
  · exact .inr (.inl ⟨rfl,rfl⟩)
  split
  · exact .inl ⟨_,_,rfl,rfl⟩
  split
  · exact .inr (.inr ⟨rfl,rfl⟩)
  split
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inl ⟨_,_,rfl,rfl⟩

theorem public_reference (q : Request) (md : Nat → StreamRead.Chunk) (a b : Nat → UInt8) :
    SameOutput q (reference q md a) (reference q md b) := by
  unfold reference
  split
  · exact .deferred
  split
  · rename_i h
    split
    · exact .deferred
    split
    · exact .tooSmall
    dsimp only
    rcases copy_pair (readRequest q h (plan q h)) q.queue md a b with
      ⟨xs,ys,ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]
      exact .sent h xs ys (StreamRead.copied_length _ _ _ _ ha)
        (StreamRead.copied_length _ _ _ _ hb)
    · rw [ha,hb]
      exact .invalid
    · rw [ha,hb]
      exact .invalid
  · exact .invalid

theorem SameOutput.metadata {q : Request} {x y : Result} (same : SameOutput q x y) :
    x.status = y.status ∧ x.report = y.report ∧ x.packet q = y.packet q := by
  cases same <;> simp_all [Result.status,Result.report,Result.packet]

/-- Both payloads are accepted from the same one-byte queue. -/
private def sample : Request :=
  ⟨0,0,true,1,7,3,2,6,128,⟨64,0,1⟩,⟨0,1,0,1200,0,0,0,1⟩,by decide,by decide⟩

private def exampleWire (v : UInt8) : List UInt8 :=
  match reference sample (fun _ => ⟨0,1⟩) (fun _ => v) with
  | .sent _ bytes => bytes
  | _ => []

theorem different_payloads :
    exampleWire 0x5a = [15,0,0,64,1,0x5a] ∧
    exampleWire 0xc3 = [15,0,0,64,1,0xc3] := by
  decide +kernel

end Quic.StreamFrame
