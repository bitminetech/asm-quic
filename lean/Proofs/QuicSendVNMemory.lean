import Expected.QuicSendVNMemory
import Proofs.QuicSendVNReference
import Proofs.QuicReseedMemory

namespace Quic.SendVN
open Quic.Baseline
export Quic.Reseed (plus)

variable {m t : View} {rd wr : Words} {p : Pointers} {a b : Address}
variable {i j n : Nat} {x : Input} {xs ys : List UInt8}

@[simp] theorem length_collect (m : View) (a : Address) (n : Nat) :
    (collect m a n).length = n := by simp [collect]

theorem admitted (d : (layout rd p).d ≤ 20) (s : (layout rd p).s ≤ 20)
    (room : 24 + (layout rd p).count ≤ (layout rd p).extent)
    (aligned : (layout rd p).count % 8 = 0) :
    Admitted (inputs m rd p) := by
  simp only [Admitted,inputs,length_collect]
  exact ⟨d,s,trivial,trivial,room,aligned⟩

theorem size_eq (m : View) (rd : Words) (p : Pointers) :
    (request (inputs m rd p)).size = actionSize (layout rd p).d (layout rd p).s := by
  simp [request,inputs]

theorem join (m : View) (a : Address) (i j : Nat) :
    collect m a (i+j) = collect m a i ++ collect m (offset a i) j := by
  simp [collect,List.range_add,List.map_map,Function.comp_def,plus]

theorem first (m : View) (a : Address) (n : Nat) :
    collect m a (n+1) = UInt8.ofBitVec (m a) :: collect m (a+1) n := by
  unfold collect
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,offset,BitVec.ofNat_add]
  intro i _
  congr 1 <;> bv_omega

theorem zeros (h : ∀ i < n, m (offset a i) = 0) :
    collect m a n = List.replicate n 0 := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [collect,List.getElem_map,List.getElem_range,List.getElem_replicate]
  rw [h i (by simpa using hi)]
  rfl

theorem eight (endian : LittleEndian rd m) (a : Address) :
    collect m a 8 = Quic.Random.little (rd a) := by
  unfold collect Quic.Random.little
  apply List.map_congr_left
  intro i hi
  rw [endian _ _ (List.mem_range.mp hi)]

theorem word_read (endian : LittleEndian rd m) (h : rd a = BitVec.ofNat 64 n) :
    collect m a 8 = word n := by rw [eight endian,h];rfl

theorem transferred (same : ∀ i < n, t (offset a i) = m (offset b i)) :
    collect t a n = collect m b n := by
  apply List.map_congr_left
  intro i hi
  rw [same i (List.mem_range.mp hi)]

theorem no_space {free : Address → Prop}
    (small : ¬ Fits (inputs m rd p))
    (counter : wr (p.node+256) = rd (p.node+256))
    (count : wr ((layout rd p).actions+16) = rd ((layout rd p).actions+16))
    (kept : ∀ a, free a → t a = m a) : Effect m t rd wr p free := by
  unfold Effect
  dsimp only
  rw [declined small]
  refine ⟨counter,?_,rfl,fun a h _ => kept a h⟩
  rw [count]
  simp [inputs,layout]

end Quic.SendVN
