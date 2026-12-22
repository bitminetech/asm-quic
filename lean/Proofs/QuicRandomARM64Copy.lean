import Proofs.QuicRandomARM64Transfer
import Proofs.QuicRandomARM64Select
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


theorem Stable.copy (h : Stable s m) (e : Entry base delta s) :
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

theorem grants (e : Entry base delta s) (span : Span s off n) (h : Stable s m)
    (fit : i+j ≤ min 32 n) :
    m.canRead (offset (digestPtr s) i) j = true ∧ m.canWrite (offset (cursor s off) i) j = true := by
  have ext := span.extent
  refine ⟨h.keep.readable _ _ (e.outputRead _ _ (by omega)),?_⟩
  rw [cursor,plus,writable h.keep]
  exact e.dstWrite _ _ (by omega)

structure CopyStart (base : Address) (s z t : State) (off n : Nat) : Prop where
  pc : t.pc = copyPC base
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  count : reg t 21 = BitVec.ofNat 64 (n-min 32 n)
  src : reg t 1 = digestPtr s
  dest : reg t 0 = cursor s off
  arg : reg t 2 = buf s+192
  lr : t.readReg64 .lr = base+168
  amount : t.mem.read64 (buf s+192) = BitVec.ofNat 64 (min 32 n)
  last : t.mem.read64 (buf s+200) = offset (cursor s off) (min 32 n)
  source : Source s z t.mem

def fastLog (base : Address) : List Event :=
  [⟨base+156,4,[]⟩,⟨base+160,4,[]⟩,⟨base+164,4,[]⟩]

theorem fastPath (e : Entry base delta s) (h : Selected base s z t off n) (fast : slow s off = false) :
    ∃ u, Path base delta t (fastLog base) u ∧ CopyStart base s z u off n := by
  have code := h.source.data.stable.code e
  have p := one (s:=t) (k:=39) code (by decide) h.pc h.live (dec39 e) (op39_eq _ _)
  let a := {t with pc := t.pc+4}
  have branch : op39 t = a := by simp [op39,h.branch,fast,a]
  rw [branch] at p
  have pcA : a.pc = base+160 := by change t.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have q := one (s:=a) (k:=40) code (by decide) pcA h.live (dec40 e) (op40_eq _ _)
  let b := op40 a
  have pcB : b.pc = base+164 := by change a.pc+4 = _;rw [pcA,BitVec.add_assoc];rfl
  have r := one (s:=b) (k:=41) code (by decide) pcB h.live (dec41 e) (op41_eq _ _)
  refine ⟨_,p.trans (q.trans r),?_,h.live,h.sp,h.keyEq,h.count,h.src,h.dest,
    congrArg (· + 192) h.sp,?_,h.amount,h.last,h.source⟩
  · change b.pc+(-868) = _
    rw [pcB,copyPC,BitVec.sub_eq_add_neg]
  · change b.pc+4 = _
    rw [pcB,BitVec.add_assoc];rfl

open Quic.Copy.ARM64 (getDst getSrc getCount expectedTrace Executes Frame)

def copyLog (base : Address) (s : State) (off n : Nat) :=
  expectedTrace (copyPC base) (cursor s off) (digestPtr s) (buf s+192) (min 32 n)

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

theorem copyPath (e : Entry base delta s) (span : Span s off n) (h : CopyStart base s z t off n) :
    ∃ u, Transfer base (some (copyLog base s off n)) t u ∧
      u.status = .Running ∧ u.pc = base+168 ∧ Frame t u ∧ Moved s off (min 32 n) t.mem u.mem := by
  have stable := h.source.data.stable
  have img := stable.copy e
  have arg : getCount t = buf s+192 := h.arg
  have src : getSrc t = digestPtr s := h.src
  have dest : getDst t = cursor s off := h.dest
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg,slotCount];exact stable.keep.readable _ _ (e.readStack _ (by decide))
  have len : (t.mem.read64 (getCount t)).toNat = min 32 n := by
    rw [arg,h.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [src,dest,len]
    exact fun _ _ fit => grants e span stable fit
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dest]
    intro i hi j hj eq
    apply span.dest hi
    change offset (cursor s off) i = offset (copyPC base) j at eq
    rw [eq];exact (e.copyFree j hj).2.2
  obtain ⟨u,run,bound,live,pc,_,copy,frame⟩ := Quic.Copy.ARM64.framedCall _ _ h.pc h.live img read perm sep
    (by rw [dest,len];exact span.fit) (by rw [src,len];exact span.src) (by rw [dest,src,len];exact span.apart)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ h.pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ h.pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dest,src,arg] at run bound
  rw [len,dest,src] at copy
  rw [len,dest] at cells
  refine ⟨u,⟨run,by unfold copyLog;omega⟩,live,pc.trans h.lr,frame,copy,⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩
  intro p hp
  exact cells p fun i hi eq => span.dest hi ((congrArg (away s) eq).mp hp)

#print axioms copyPath
end Quic.Random.ARM64
