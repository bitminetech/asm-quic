import Proofs.QuicHkdfExtractARM64Local

namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


structure Leaf (base : Address) (s t : State) (k ret : Nat) : Prop where
  live : t.status = .Running
  sp : t.sp = work s
  salt : reg t 19 = reg s 0
  ikm : reg t 20 = reg s 1
  dst : reg t 21 = reg s 2
  fixed : Local s t.mem
  dest : reg t 0 = spot s k
  amount : t.mem.read64 (spot s 1184) = 32
  lr : reg t 30 = atByte base ret
  hi : k+32 ≤ 928

section

theorem Stable.zero (h : Stable s m) (e : Entry os base s) :
    Quic.Zero.ARM64.HasImage (zeroPC base) m := by
  intro i
  have fit : i.val < 12 := i.isLt
  obtain ⟨al,exec,read⟩ := e.zeroLoaded i
  let a := Quic.Zero.ARM64.site (zeroPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (zeroPC base) (4*i.val+j) from plus _ _ _]
    exact h.clearRead e (e.zeroFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  change m.allPerm _ a 4 = true
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

open Quic.Zero.ARM64 (getDst getCount expectedTrace Executes Frame)

theorem uniqueZero {xs ys} (first : Executes base xs s t) (second : Executes base ys s u)
    (length : xs.length = ys.length) : t = u := by
  induction first generalizing ys u with
  | stop => cases second <;> simp_all
  | next _ fetched _ ih =>
    cases second with
    | stop => simp at length
    | next _ fetched' following =>
      cases Option.some.inj (fetched.symm.trans fetched')
      exact ih following (by simpa using length)


def zeroLog (base : Address) (s : State) (k : Nat) :=
  expectedTrace (zeroPC base) (spot s k) (spot s 1184) 32

theorem zeroLeaf (e : Entry os base s) (h : Leaf base s t k ret)
    (pc : t.pc = zeroPC base) (ptr : reg t 1 = spot s 1184) :
    ∃ u, Executes (zeroPC base) (zeroLog base s k) t u ∧
      At base s u ret ∧ Changed s k 32 t.mem u.mem ∧
      ∀ i < 32, u.mem.read8 (atByte (spot s k) i) = 0 := by
  have hi := h.hi
  have img := h.fixed.stable.zero e
  have arg : getCount t = spot s 1184 := ptr
  have dst : getDst t = spot s k := h.dest
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact h.fixed.read e (by decide)
  have len : (t.mem.read64 (getCount t)).toNat = 32 := by
    rw [arg,h.amount];rfl
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canWrite (Quic.Zero.address (getDst t) i) j = true := by
    rw [dst,len]
    intro i j fit
    change t.mem.canWrite (atByte (atByte (bottom s) k) i) j = true
    rw [plus];exact h.fixed.permit e (by omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Zero.ARM64.words.length*4 →
      Quic.Zero.address (getDst t) i ≠ Quic.Zero.address (zeroPC base) j := by
    rw [len,dst]
    intro i fit j hj eq
    have away := e.off.mp (e.zeroFree j hj).1
    apply away
    change atByte (atByte (bottom s) k) i = offset (zeroPC base) j at eq
    rw [← eq,plus];exact e.stack.absolute (by omega)
  have fit : (spot s k).toNat + 32 ≤ 2^64 := e.stack.segment (by omega) (by omega)
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Zero.ARM64.framedCall _ _ pc h.live img read perm sep
    (by rw [dst,len];exact fit)
  obtain ⟨v,exec,cells⟩ := Quic.Zero.ARM64.cellsCall _ _ pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Zero.ARM64.accessCall _ _ pc h.live img read perm sep
  have eq := uniqueZero run exec rfl
  have eq' := uniqueZero run exec' rfl
  subst v w
  rw [len,dst,arg] at run
  rw [len,dst] at data
  rw [len,dst] at cells
  have d : Changed s k 32 t.mem u.mem := by
    refine ⟨⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩
    intro a outside
    apply cells
    rintro i hlt rfl
    exact outside (inside fit hlt)
  refine ⟨u,run,⟨rip.trans h.lr,live,(congrArg State.sp frame.2).trans h.sp,?_,?_,?_,
    h.fixed.next e d (by omega) (by omega) (by omega)⟩,d,?_⟩
  · exact (frame.1 19 (by decide) (by decide)).trans h.salt
  · exact (frame.1 20 (by decide) (by decide)).trans h.ikm
  · exact (frame.1 21 (by decide) (by decide)).trans h.dst
  · intro i hi'
    rw [data,if_pos (show Quic.Zero.Inside (spot s k) 32 _ from inside fit hi')]

end

section

theorem Stable.copy (h : Stable s m) (e : Entry os base s) :
    Quic.Copy.ARM64.HasImage (copyPC base) m := by
  intro i
  have fit : i.val < 14 := i.isLt
  obtain ⟨al,exec,read⟩ := e.copyLoaded i
  let a := Quic.Copy.ARM64.site (copyPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (copyPC base) (4*i.val+j) from plus _ _ _]
    exact h.clearRead e (e.copyFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  change m.allPerm _ a 4 = true
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

open Quic.Copy.ARM64 (getDst getSrc getCount expectedTrace Executes Frame)

theorem uniqueCopy {xs ys} (first : Executes base xs s t) (second : Executes base ys s u)
    (length : xs.length = ys.length) : t = u := by
  induction first generalizing ys u with
  | stop => cases second <;> simp_all
  | next _ fetched _ ih =>
    cases second with
    | stop => simp at length
    | next _ fetched' following =>
      cases Option.some.inj (fetched.symm.trans fetched')
      exact ih following (by simpa using length)


def copyLog (base : Address) (s : State) (src : Address) (k : Nat) :=
  expectedTrace (copyPC base) (spot s k) src (spot s 1184) 32

theorem copyLeaf (e : Entry os base s) (h : Leaf base s t k ret)
    (pc : t.pc = copyPC base) (ptr : reg t 2 = spot s 1184)
    (sr : getSrc t = src) (g : Source (bottom s) 1200 src)
    (ne : src ≠ 0) (source : Readable s.mem src 32) :
    ∃ u, Executes (copyPC base) (copyLog base s src k) t u ∧
      At base s u ret ∧ Changed s k 32 t.mem u.mem ∧
      Filled s.mem.read8 u.mem.read8 src (spot s k) := by
  have hi := h.hi
  have img := h.fixed.stable.copy e
  have arg : getCount t = spot s 1184 := ptr
  have dst : getDst t = spot s k := h.dest
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact h.fixed.read e (by decide)
  have len : (t.mem.read64 (getCount t)).toNat = 32 := by
    rw [arg,h.amount];rfl
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [sr,dst,len]
    intro i j fit
    refine ⟨h.fixed.stable.keep.readable _ _ (source i j fit),?_⟩
    change t.mem.canWrite (atByte (atByte (bottom s) k) i) j = true
    rw [plus];exact h.fixed.permit e (by omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dst]
    intro i fit j hj eq
    have away := e.off.mp (e.copyFree j hj).1
    apply away
    change atByte (atByte (bottom s) k) i = offset (copyPC base) j at eq
    rw [← eq,plus];exact e.stack.absolute (by omega)
  have fit : (spot s k).toNat + 32 ≤ 2^64 := e.stack.segment (by omega) (by omega)
  have apart : Quic.Copy.Separated (spot s k) src 32 :=
    fun a hit overlap => (g ne).2 a overlap (e.stack.sub (i:=k) (j:=32) (by omega) (by omega) _ hit)
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ pc h.live img read perm sep
    (by rw [dst,len];exact fit) (by rw [sr,len];exact (g ne).1) (by rw [dst,sr,len];exact apart)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at data
  rw [len,dst] at cells
  have d : Changed s k 32 t.mem u.mem := by
    refine ⟨⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩
    intro a outside
    apply cells
    rintro i hlt rfl
    exact outside (inside fit hlt)
  refine ⟨u,run,⟨rip.trans h.lr,live,(congrArg State.sp frame.2).trans h.sp,?_,?_,?_,
    h.fixed.next e d (by omega) (by omega) (by omega)⟩,d,?_⟩
  · exact (frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans h.salt
  · exact (frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.ikm
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.dst
  · apply Filled.copy ne
    intro i hi'
    rw [data,if_pos (show Quic.Copy.Inside (spot s k) 32 _ from inside fit hi')]
    have delta : (atByte (spot s k) i).toNat - (spot s k).toNat = i := by
      rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [delta]
    exact h.fixed.source e g ne hi'

end

#print axioms copyLeaf
#print axioms zeroLeaf
end Quic.HkdfExtract.ARM64
