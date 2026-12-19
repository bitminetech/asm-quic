import Expected.QuicTPReadData
import Proofs.QuicTPRead
import Proofs.QuicStreamDropRxWords

namespace Quic.TPRead.Registered
open Quic.HeapAlloc (Bytes readLE)

theorem outside {i : Nat} (m : Bytes) (wire : Wire)
    (flag : i ≠ 74) (token : i < 144 ∨ 160 ≤ i) (fields : i < 2040 ∨ extent ≤ i) :
    after m wire i = m i := by
  unfold after
  cases parse (context m) (wire.length / 2) {} wire
  · rfl
  · rename_i p
    change publish m p i = m i
    have out : ¬(2040 ≤ i ∧ i < extent) := by omega
    have skip : ¬(144 ≤ i ∧ i < 160) := by omega
    cases ht : p.token <;> simp [publish,ht,out,skip,flag]

theorem unchanged {m post : Bytes} {wire : Wire} {status : Nat}
    (h : outcome m post wire status) (bad : status ≠ 0) :
    status = 8 ∧ ∀ i < extent, post i = m i := by
  have eq := h.1
  have all := h.2
  unfold after at all
  unfold reference at eq
  split at eq <;> simp_all

def bounded (l : Limits) : Prop :=
  l.idle < 2^64 ∧ l.udp < 2^64 ∧ l.maxData < 2^64 ∧
  l.localStream < 2^64 ∧ l.remoteStream < 2^64 ∧ l.streams < 2^64 ∧
  l.exponent < 2^64 ∧ l.delay < 2^64 ∧ l.cidLimit < 2^64

structure Staged (p : Pending) : Prop where
  words : bounded p.limits
  token : ∀ bytes, p.token = some bytes → bytes.length = 16

theorem integer_bound {l l' : Limits} {id v : Nat} (h : bounded l)
    (fit : v < 2^62) (ok : integer l id v = some l') : bounded l' := by
  unfold integer at ok
  split at ok <;> (try split at ok) <;> simp at ok <;>
    subst l' <;> simp only [bounded] at * <;> omega

theorem accept_bound {p q : Pending} (c : Context) (id : Nat) (v : Wire)
    (h : Staged p) (ok : accept c p id v = some q) : Staged q := by
  have same : ∀ xs, Staged {p with seen := xs} := fun _ => ⟨h.words,h.token⟩
  by_cases unknown : 16 < id
  · simp [accept,unknown] at ok
    exact ok ▸ h
  by_cases seen : id ∈ p.seen
  · simp [accept,unknown,seen,guard] at ok
    contradiction
  simp [accept,unknown,seen,guard] at ok
  split at ok
  all_goals try
    split at ok
    · simp at ok
      subst q
      first | exact same _ | exact ⟨h.words,by simp_all⟩
    · contradiction
  cases d : (EthLib.Networking.Quic.Varint.decodeList v).toOption with
  | none => simp [d] at ok
  | some x =>
    obtain ⟨n,r⟩ := x
    cases r with
    | cons => simp [d] at ok
    | nil =>
      cases i : integer p.limits id n.val with
      | none => simp [d,i] at ok
      | some l =>
        simp [d,i] at ok
        subst q
        exact ⟨integer_bound h.words n.isLt i,h.token⟩

theorem parse_bound {p q : Pending} (c : Context) (fuel : Nat) (wire : Wire)
    (h : Staged p) (ok : parse c fuel p wire = some q) : Staged q := by
  induction fuel generalizing p wire with
  | zero =>
    cases wire with
    | nil => simp [parse] at ok; exact ok.2 ▸ h
    | cons => contradiction
  | succ fuel ih =>
    cases wire with
    | nil => simp [parse] at ok; exact ok.2 ▸ h
    | cons b xs =>
      cases f : field (b :: xs) with
      | none => simp [parse,f] at ok
      | some x =>
        obtain ⟨id,v,rest⟩ := x
        cases a : accept c p id v with
        | none => simp [parse,f,a] at ok
        | some r =>
          simp [parse,f,a] at ok
          exact ih rest (accept_bound c id v h a) ok

theorem staged (c : Context) (wire : Wire) {p : Pending}
    (ok : parse c (wire.length / 2) {} wire = some p) : Staged p := by
  have init : Staged {} := ⟨by simp [bounded], by simp⟩
  exact parse_bound c (wire.length / 2) wire init ok

theorem tx_bound (m : Bytes) : (state m).txMax < 2^64 := by
  simp only [state]
  rw [show 2^64 = 256^8 by decide]
  exact Quic.StreamDropRx.readLE_bound m 2112 8

theorem committed_tx_bound {s : State} {p : Pending} (h : Staged p) (tx : s.txMax < 2^64) :
    (commit s p).txMax < 2^64 := by
  have v := h.words.2.2.1
  change max s.txMax p.limits.maxData < 2^64
  omega

open Quic.StreamDropRx (readLE_agree readLE_succ read_write_eq)

theorem readback_word (m : Bytes) (p : Pending) (j x : Nat)
    (index : j < 10) (fit : x < 2^64)
    (entry : (resultWords (commit (state m) p))[j]? = some x) :
    readLE (publish m p) (2040 + 8*j) 8 = x := by
  let w : Quic.HeapAlloc.Write := ⟨2040 + 8*j,8,x⟩
  have wh : readLE (w.apply m) (2040 + 8*j) 8 = x :=
    (read_write_eq m w).trans (Nat.mod_eq_of_lt fit)
  rw [← wh]
  apply readLE_agree
  intro i hi
  have inRange : 2040 ≤ 2040 + 8*j + i ∧ 2040 + 8*j + i < extent := by
    unfold extent; omega
  have div : (2040 + 8*j + i - 2040) / 8 = j := by omega
  have rem : (2040 + 8*j + i - 2040) % 8 = i := by omega
  simp [publish,inRange,div,rem,entry,w,Quic.HeapAlloc.Write.apply,hi,
    EthLib.Base.ByteOrder.toLE,Vector.getD,Nat.shiftRight_eq_div_pow,Nat.pow_mul,
    show (2 : Nat)^8 = 256 by decide]

theorem token_present (m : Bytes) {p : Pending} {bs : Wire} (h : p.token = some bs) :
    (readLE (publish m p) 72 8).testBit 16 = true := by
  rw [readLE_succ,readLE_succ,readLE_succ,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  have byte : (publish m p 74).toNat % 2 = 1 := by
    have b : publish m p 74 = m 74 ||| 1 := by simp [publish,h]
    rw [b]
    simp
  have lo := UInt8.toNat_lt (publish m p 72)
  have hi := UInt8.toNat_lt (publish m p 73)
  change ((publish m p 72).toNat + 256 * ((publish m p 73).toNat +
    256 * ((publish m p 74).toNat + 256 * readLE (publish m p) 75 5))) / 65536 % 2 = 1
  omega

theorem new_token (m : Bytes) {p : Pending} {bs : Wire} (h : p.token = some bs)
    (len : bs.length = 16) : octets (publish m p) 144 16 = bs := by
  apply List.ext_getElem
  · simp [octets,len]
  · intro i hi hj
    have lt : i < 16 := by omega
    have small : 144 + i < 2040 := by omega
    have tok : 144 + i < 160 := by omega
    have ne : 144 + i ≠ 74 := by omega
    simp [octets,publish,h, Nat.not_le.mpr small,ne,tok,List.getElem?_eq_getElem hj]

theorem token_eq (m : Bytes) (p : Pending)
    (len : ∀ bs, p.token = some bs → bs.length = 16) :
    (state (publish m p)).token = (commit (state m) p).token := by
  cases h : p.token with
  | some bs =>
    simp [state,commit,h,token_present m h,new_token m h (len _ h)]
  | none =>
    have f : readLE (publish m p) 72 8 = readLE m 72 8 := by
      apply readLE_agree
      intro i hi
      have lt : 72 + i < 2040 := by omega
      simp [publish,h,Nat.not_le.mpr lt]
    have t : octets (publish m p) 144 16 = octets m 144 16 := by
      apply List.map_congr_left
      intro i hi
      have lt : 144 + i < 2040 := by simp at hi; omega
      simp [publish,h,Nat.not_le.mpr lt]
    simp [state,commit,h,f,t]

theorem readback (m : Bytes) {p : Pending} (h : Staged p) :
    state (publish m p) = commit (state m) p := by
  obtain ⟨a,b,c,d,e,f,g,k,l⟩ := h.words
  have tok := token_eq m p h.token
  have tx := committed_tx_bound h (tx_bound m)
  have w := readback_word m p
  have w0 := w 0 _ (by decide) a rfl
  have w1 := w 1 _ (by decide) b rfl
  have w2 := w 2 _ (by decide) c rfl
  have w3 := w 3 _ (by decide) d rfl
  have w4 := w 4 _ (by decide) e rfl
  have w5 := w 5 _ (by decide) f rfl
  have w6 := w 6 _ (by decide) g rfl
  have w7 := w 7 _ (by decide) k rfl
  have w8 := w 8 _ (by decide) l rfl
  have w9 := w 9 _ (by decide) tx rfl
  simp only [Nat.reduceMul,Nat.reduceAdd] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9
  rw [show state (publish m p) =
    ⟨limits (publish m p),(state (publish m p)).token,readLE (publish m p) 2112 8⟩ from rfl]
  simp only [limits,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,tok]
  rfl

theorem realizes (m : Bytes) (wire : Wire) :
    state (after m wire) = (reference (context m) (state m) wire).2 := by
  unfold after reference
  cases hp : parse (context m) (wire.length / 2) {} wire with
  | none => rfl
  | some p => exact readback m (staged _ _ hp)

theorem prefix_state {m n : Bytes} (eq : ∀ i < extent, m i = n i) : state m = state n := by
  have word_eq : ∀ a ≤ 2112, readLE m a 8 = readLE n a 8 := by
    intro a ha
    apply readLE_agree
    intro i hi
    exact eq _ (by unfold extent; omega)
  have token_eq : octets m 144 16 = octets n 144 16 := by
    apply List.map_congr_left
    intro i hi
    apply eq
    simp only [List.mem_range] at hi
    unfold extent
    omega
  simp only [state,limits,token_eq,word_eq 72 (by decide),word_eq 2040 (by decide),
    word_eq 2048 (by decide),word_eq 2056 (by decide),word_eq 2064 (by decide),
    word_eq 2072 (by decide),word_eq 2080 (by decide),word_eq 2088 (by decide),
    word_eq 2096 (by decide),word_eq 2104 (by decide),word_eq 2112 (by decide)]

theorem outcome_reference {m post : Bytes} {wire : Wire} {status : Nat}
    (h : outcome m post wire status) :
    (status,state post) = reference (context m) (state m) wire := by
  rw [h.1,prefix_state h.2,realizes]

end Quic.TPRead.Registered
