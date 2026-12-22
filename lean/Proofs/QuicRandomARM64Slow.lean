import Proofs.QuicRandomARM64Steps
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {z v : State} {m l : Memory} {off n k i j : Nat} {x : Address}


def wordsLog (base : Address) (s : State) (off i : Nat) : List Event :=
  (List.range i).flatMap fun j => testLog base ++ wordLog base s off (8*j)

def bytesLog (base : Address) (s : State) (off first i : Nat) : List Event :=
  (List.range i).flatMap fun j => [⟨base+204,4,[]⟩] ++ byteLog base s off (first+j)

theorem wordsLength (base : Address) (s : State) (off i : Nat) :
    (wordsLog base s off i).length = 6*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold wordsLog at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [testLog,wordLog];omega

theorem bytesLength (base : Address) (s : State) (off first i : Nat) :
    (bytesLog base s off first i).length = 5*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold bytesLog at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [byteLog];omega

theorem wordsPath (e : Entry base delta s) (span : Span s off n)
    (h : Moving base s z t m off n 0 180) (bound : 8*i ≤ min 32 n) :
    ∃ u, Path base delta t (wordsLog base s off i) u ∧ Moving base s z u m off n (8*i) 180 := by
  induction i with
  | zero => exact ⟨_,.done _,h⟩
  | succ i ih =>
    obtain ⟨a,p,g⟩ := ih (by omega)
    obtain ⟨b,q,k⟩ := wordTest e g
    rw [if_neg (by omega)] at k
    obtain ⟨c,r,l⟩ := wordStep e span k (by omega)
    unfold wordsLog
    rw [List.range_succ,List.flatMap_append,Nat.mul_succ]
    exact ⟨_,p.trans (q.trans r),l⟩

theorem bytesPath (e : Entry base delta s) (span : Span s off n)
    (h : Moving base s z t m off n k 204) (bound : k+i ≤ min 32 n) :
    ∃ u, Path base delta t (bytesLog base s off k i) u ∧ Moving base s z u m off n (k+i) 204 := by
  induction i with
  | zero => exact ⟨_,.done _,h⟩
  | succ i ih =>
    obtain ⟨a,p,g⟩ := ih (by omega)
    obtain ⟨b,q,k'⟩ := byteTest e g
    rw [if_neg (by omega)] at k'
    obtain ⟨c,r,l⟩ := byteStep e span k' (by omega)
    unfold bytesLog
    rw [List.range_succ,List.flatMap_append]
    exact ⟨_,p.trans (q.trans r),l⟩

def inlineLog (base : Address) (s : State) (off n : Nat) : List Event :=
  let k := min 32 n
  slowLog base s ++ (wordsLog base s off (k/8) ++
    (testLog base ++ (bytesLog base s off (8*(k/8)) (k%8) ++ [⟨base+204,4,[]⟩])))

theorem inlineLength (base : Address) (s : State) (off n : Nat) :
    (selectLog base s ++ inlineLog base s off n).length ≤ 176 := by
  simp only [inlineLog,List.length_append,wordsLength,bytesLength]
  simp [selectLog,slowLog,testLog] <;> omega

theorem slowPath (e : Entry base delta s) (span : Span s off n)
    (h : Selected base s z t off n) (slowly : slow s off = true) :
    ∃ u, Path base delta t (inlineLog base s off n) u ∧ Sent base s z u off n := by
  obtain ⟨a,p,g⟩ := slowStart e h slowly
  obtain ⟨b,q,k⟩ := wordsPath e span g (i:=min 32 n/8) (by omega)
  obtain ⟨c,r,l⟩ := wordTest e k
  rw [if_pos (by omega)] at l
  obtain ⟨d,y,f⟩ := bytesPath e span l (i:=min 32 n%8) (by omega)
  rw [Nat.div_add_mod] at f
  obtain ⟨u,w,last⟩ := byteTest e f
  rw [if_pos (Nat.le_refl _)] at last
  exact ⟨_,p.trans (q.trans (r.trans (y.trans w))),last.pc,last.live,last.sp,last.keyEq,last.count,
    last.dest,last.moved.emitted e span last.before.data last.before.hash⟩

#print axioms slowPath
end Quic.Random.ARM64
