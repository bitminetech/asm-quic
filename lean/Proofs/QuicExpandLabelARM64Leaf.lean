import Proofs.QuicExpandLabelARM64Loop

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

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



def copyLog (base : Address) (s : State) (src dst : Address) (n : Nat) :=
  expectedTrace (copyPC base) dst src (spot s 1392) n

theorem copyLeaf (e : Entry os base s) (g : Transfer s src dst n)
    (pc : t.pc = copyPC base) (live : t.status = .Running) (sp : t.sp = work s)
    (fixed : Stable s t.mem) (lr : reg t 30 = atByte base ret)
    (arg : getCount t = spot s 1392) (sr : getSrc t = src) (dr : getDst t = dst)
    (amount : t.mem.read64 (spot s 1392) = BitVec.ofNat 64 n) :
    ∃ u, Executes (copyPC base) (copyLog base s src dst n) t u ∧
      At base s u ret ∧ Copied t u src dst n := by
  have img := fixed.copy e
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact fixed.keep.readable _ _ (e.stackRead 1392 8 (by decide))
  have len : (t.mem.read64 (getCount t)).toNat = n := by
    have := g.count
    rw [arg,amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [sr,dr,len]
    exact fun i j fit => ⟨fixed.keep.readable _ _ (g.read i j fit),
      (writable fixed.keep _ _).trans (g.write i j fit)⟩
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dr]
    intro i fit j hj eq
    apply g.away _ (inside g.dstEnd fit)
    rw [show atByte dst i = offset (copyPC base) j from eq]
    exact .inl (e.copyFree j hj)
  obtain ⟨u,run,_,al,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ pc live img read perm sep
    (by rw [dr,len];exact g.dstEnd) (by rw [sr,len];exact g.srcEnd) (by rw [dr,sr,len];exact g.apart)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ pc live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ pc live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dr,sr,arg] at run
  rw [len,dr,sr] at data
  rw [len,dr] at cells
  have keep : Retained t.mem u.mem := ⟨fun _ no => (no trivial).elim,rights,reads⟩
  have away : ∀ a, ¬ within dst n a → u.mem.cells a = t.mem.cells a := by
    intro a outside
    apply cells
    rintro i hlt rfl
    exact outside (inside g.dstEnd hlt)
  have stable : Stable s u.mem := ⟨fixed.keep.trans keep,fun p hp =>
    (away p (fun hit => g.away p hit hp)).trans (fixed.frame p hp)⟩
  refine ⟨u,run,⟨rip.trans lr,al,(congrArg State.sp frame.2).trans sp,stable⟩,
    ⟨frame.1 19 (by decide) (by decide) (by decide) (by decide),
     frame.1 20 (by decide) (by decide) (by decide) (by decide),
     frame.1 21 (by decide) (by decide) (by decide) (by decide),
     frame.1 22 (by decide) (by decide) (by decide) (by decide),
     frame.1 23 (by decide) (by decide) (by decide) (by decide),
     frame.1 24 (by decide) (by decide) (by decide) (by decide),
     frame.1 25 (by decide) (by decide) (by decide) (by decide),
     frame.1 26 (by decide) (by decide) (by decide) (by decide)⟩,keep,away,?_⟩
  intro i hi
  rw [data,if_pos (show Quic.Copy.Inside dst n _ from inside g.dstEnd hi)]
  have delta : (atByte dst i).toNat - dst.toNat = i := by
    have := g.dstEnd
    rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [delta]
  rfl

#print axioms copyLeaf
end Quic.ExpandLabel.ARM64
