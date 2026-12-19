import Expected.QuicTPReadPublic
import Proofs.QuicTPReadDisclosure
import Proofs.QuicTPReadWindow

namespace Quic.TPRead
open EthLib.Networking.Quic

theorem PublicWire.frame {a b : Wire} {c d : Context} (h : PublicWire c d a b) :
    framing a = framing b := by cases h <;> assumption

theorem PublicWire.size {a b : Wire} {c d : Context} (h : PublicWire c d a b) :
    a.length = b.length := congrArg Prod.fst h.frame

theorem erased_accept {p q : Pending} {c d : Context} {id : Nat} {x y : Wire}
    (ctx : PublicContext c d) (start : erase p = erase q) (len : x.length = y.length)
    (value : publicValue c id x = publicValue d id y) :
    (accept c p id x).map erase = (accept d q id y).map erase := by
  rw [erase_before c p,erase_before d q,start]
  by_cases unknown : 16 < id
  · simp [accept,unknown]
  by_cases duplicate : id ∈ (erase q).seen
  · simp [accept,unknown,duplicate,guard]
    rfl
  simp [accept,unknown,duplicate,guard,ctx.server,ctx.retried,len]
  split
  · simp [publicValue] at value
    rw [value]
  · split <;> simp [erase] <;> rfl
  · have empty : x = [] ↔ y = [] := by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,len]
    simp only [empty]
  · rfl
  · simp [publicValue] at value
    rw [value]
  · simp [publicValue] at value
    rw [value]
  · have eq : x = y := by
      unfold publicValue at value
      split at value <;> simp_all
      split at value <;> simp_all <;> omega
    rw [eq]

theorem public_step {c d : Context} {p q : Pending} {a b : Wire}
    (ctx : PublicContext c d) (start : erase p = erase q)
    (inputs : PublicWire c d a b) :
    (parse c (a.length / 2) p a).map erase =
      (parse d (b.length / 2) q b).map erase ∧
    decisions c (a.length / 2) p a = decisions d (b.length / 2) q b := by
  have size := inputs.size
  rw [size]
  generalize b.length / 2 = fuel
  induction fuel generalizing p q a b with
  | zero =>
    have seen := congrArg Pending.seen start
    simp only [erase] at seen
    cases a <;> cases b <;> simp_all [parse,decisions,complete,ctx.server,ctx.retried]
  | succ n ih =>
    cases a <;> cases b <;> try simp at size
    case nil.nil =>
      have seen := congrArg Pending.seen start
      simp only [erase] at seen
      simp only [parse,decisions,complete,seen,ctx.server,ctx.retried]
      split <;> simp_all
    case cons.cons =>
      cases inputs with
      | stop _ l r => simp [parse,decisions,l,r]
      | @next _ _ id x y xs ys header l r len value rest =>
        have eq := erased_accept ctx start len value
        cases left : accept c p id x <;> cases right : accept d q id y <;>
          simp [left,right] at eq
        · simp [parse,decisions,l,r,left,right,len,rest.size]
        · have tail := ih eq rest rest.size
          simp [parse,decisions,l,r,left,right,len,rest.size,tail.1,tail.2]

theorem header_width {a b : Wire} (h : selector a = selector b) : width a = width b := by
  cases a <;> cases b <;> simp_all [selector,width]

theorem tag_args {c d : Context} {a b : Wire} (h : PublicWire c d a b) :
    (window a).length = (window b).length ∧ width a = width b := by
  rw [copy_size,copy_size,h.size]
  exact ⟨rfl,header_width (congrArg (fun z => z.2.1) h.frame)⟩

theorem length_args {c d : Context} {a b xs : Wire} {id : Varint}
    (h : PublicWire c d a b)
    (left : (Varint.decodeList a).toOption = some (id,xs)) :
    ∃ ys, (Varint.decodeList b).toOption = some (id,ys) ∧
      xs.length = ys.length ∧ (window xs).length = (window ys).length ∧
      width xs = width ys := by
  have same := congrArg (fun z => z.2.2) h.frame
  cases r : (Varint.decodeList b).toOption with
  | none => simp [framing,left,r] at same
  | some value =>
    obtain ⟨v,ys⟩ := value
    simp [framing,left,r] at same
    obtain ⟨tag,len,sel⟩ := same
    have eq : id = v := Fin.ext tag
    subst v
    exact ⟨ys,rfl,len,by rw [copy_size,copy_size,len],header_width sel⟩

theorem integer_args {c d : Context} {id : Nat} {x y : Wire}
    (known : id ≤ 16) (kind : id ∉ [0,2,12,13,15,16])
    (value : publicValue c id x = publicValue d id y) : x = y := by
  simp at kind
  unfold publicValue at value
  split at value <;> simp_all
  split at value <;> simp_all <;> omega

theorem PublicWire.refl (c : Context) (wire : Wire) : PublicWire c c wire wire := by
  cases e : field wire with
  | none => exact .stop rfl e e
  | some z =>
    obtain ⟨id,v,rest⟩ := z
    have bound := field_bound e
    exact .next rfl e e rfl rfl (PublicWire.refl c rest)
termination_by wire.length
decreasing_by omega

theorem public_status {c d : Context} (s t : State) {a b : Wire}
    (ctx : PublicContext c d) (inputs : PublicWire c d a b) :
    (reference c s a).1 = (reference d t b).1 ∧
      decisions c (a.length / 2) {} a = decisions d (b.length / 2) {} b := by
  obtain ⟨eq,trace⟩ := public_step (p := {}) (q := {}) ctx rfl inputs
  refine ⟨?_,trace⟩
  unfold reference
  cases l : parse c (a.length / 2) {} a <;> cases r : parse d (b.length / 2) {} b <;>
    simp [l,r] at eq ⊢

namespace Example

theorem token_public : PublicWire context context (wire 0) (wire 255) ∧
    window (wire 0) ≠ window (wire 255) := by
  refine ⟨.next (id := 2) (v := List.replicate 16 0) (w := List.replicate 16 255)
    (xs := [15,0,0,0]) (ys := [15,0,0,0]) rfl rfl rfl rfl rfl (.refl _ _),by decide +kernel⟩

def peer (x : UInt8) : Context := ⟨true,false,[],[x],[]⟩

theorem distinct_ids : PublicContext (peer 1) (peer 2) ∧
    PublicWire (peer 1) (peer 2) [15,1,1] [15,1,2] ∧
    (reference (peer 1) initial [15,1,1]).1 = 0 ∧
    (reference (peer 2) initial [15,1,2]).1 = 0 := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩, .next (id := 15) (v := [1]) (w := [2])
    (xs := []) (ys := []) rfl rfl rfl rfl rfl (.stop rfl rfl rfl),by decide +kernel⟩

end Example
end Quic.TPRead
