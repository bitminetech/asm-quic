import Proofs.QuicInitialDeriveARM64Init

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Quic.ExpandLabel (Span)

structure ForCopy (base : Address) (s t : State) (src : Address) (k n ret : Nat) : Prop where
  pc : t.pc = copyPC base
  live : t.status = .Running
  sp : t.sp = work s
  size : reg t 21 = s.mem.read64 (reg s 1)
  dst : reg t 20 = reg s 0
  cid : reg t 19 = reg s 1
  fixed : Local s t.mem
  source : reg t 1 = src
  dest : reg t 0 = spot s k
  amount : t.mem.read64 (spot s 1888) = BitVec.ofNat 64 n
  ptr : reg t 2 = spot s 1888
  lr : reg t 30 = atByte base ret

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


def copyLog (base : Address) (s : State) (src : Address) (k n : Nat) :=
  expectedTrace (copyPC base) (spot s k) src (spot s 1888) n

open Quic.Copy.ARM64 (loopTrace coreTrace chunkWidth)

private theorem loopBound (base dst src : Address) (n : Nat) (eight : Bool) :
    (loopTrace base dst src n eight).length ≤ 6*n + (if eight then 5 else 3) := by
  rw [loopTrace]
  split
  next h =>
    have len : (coreTrace base dst src 0 (chunkWidth eight)).length ≤ 6 := by
      cases eight <;> simp [coreTrace,chunkWidth]
    have recBound := loopBound base (Quic.Copy.address dst (chunkWidth eight))
      (Quic.Copy.address src (chunkWidth eight)) (n-chunkWidth eight) eight
    simp only [List.length_append]
    have : 0 < chunkWidth eight := by cases eight <;> decide
    omega
  next =>
    cases eight
    · simp
    · simp only [if_true,List.length_append,List.length_cons,List.length_nil]
      have := loopBound base dst src n false
      simp only [Bool.false_eq_true,if_false] at this
      omega
termination_by 2*n + if eight then 1 else 0
decreasing_by
  · cases eight <;> simp [chunkWidth] at * <;> omega
  · cases eight <;> simp [chunkWidth] at * <;> omega

theorem copyLength (base : Address) (s : State) (src : Address) (k n : Nat) :
    (copyLog base s src k n).length ≤ 6*n+6 := by
  have := loopBound (copyPC base) (spot s k) src n true
  simp only [copyLog,expectedTrace,List.length_cons,if_true] at *
  omega

theorem ForCopy.run (h : ForCopy base s t src k n ret) (e : Entry os base s)
    (span : Span (bottom s) 1904 src n) (source : Readable s.mem src n)
    (lo : 1528 ≤ k) (hi : k+n ≤ 1600) :
    ∃ u, Executes (copyPC base) (copyLog base s src k n) t u ∧ At base s u ret ∧
      Changed s k n t.mem u.mem ∧
      ∀ i < n, u.mem.read8 (atByte (spot s k) i) = s.mem.read8 (atByte src i) := by
  have sr : getSrc t = src := h.source
  have ptr := h.ptr
  have pc := h.pc
  have extent := span.bound
  have img := h.fixed.stable.copy e
  have arg : getCount t = spot s 1888 := ptr
  have dst : getDst t = spot s k := h.dest
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact h.fixed.read e (by decide)
  have len : (t.mem.read64 (getCount t)).toNat = n := by
    rw [arg,h.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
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
  have fit : (spot s k).toNat + n ≤ 2^64 := e.stack.segment (by omega) (by omega)
  have apart : Quic.Copy.Separated (spot s k) src n :=
    fun a hit x => span.apart a x (inStack (i:=k) (j:=n) e.stack (by omega) _ hit)
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ pc h.live img read perm sep
    (by rw [dst,len];exact fit) (by rw [sr,len];exact extent) (by rw [dst,sr,len];exact apart)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at data
  rw [len,dst] at cells
  have d : Changed s k n t.mem u.mem := by
    refine ⟨⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩
    intro a outside
    apply cells
    rintro i hlt rfl
    exact outside (inside fit hlt)
  refine ⟨u,run,⟨rip.trans h.lr,live,(congrArg State.sp frame.2).trans h.sp,?_,?_,?_,
    h.fixed.next e d (by omega) (by omega) (by omega)⟩,d,?_⟩
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.size
  · exact (frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.dst
  · exact (frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans h.cid
  · intro i hi'
    rw [data,if_pos (show Quic.Copy.Inside (spot s k) n _ from inside fit hi')]
    have diff : (atByte (spot s k) i).toNat - (spot s k).toNat = i := by
      rw [Quic.DeriveKeys.pos fit hi'];omega
    rw [diff]
    change t.mem.read8 (atByte src i) = _
    simp only [Memory.read8]
    rw [h.fixed.unchanged _ (e.off.mpr (span.away hi'))]

#print axioms ForCopy.run
end Quic.InitialDerive.ARM64
