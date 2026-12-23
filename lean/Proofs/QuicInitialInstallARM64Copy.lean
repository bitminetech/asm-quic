import Expected.QuicInitialInstallARM64CopyEntry
import Proofs.QuicInstallKeysARM64Grants
import Proofs.QuicCopyARM64
import Proofs.QuicInitialInstallTransfers
import Proofs.QuicInitialInstallARM64Ready
namespace Quic.InitialInstall.ARM64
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



open Quic.InstallKeys (Direction)
open Quic.InstallKeys.ARM64 (wordRead)
variable {d : Direction} {done : List UInt8}

def source (base : Address) (s : State) (d : Direction) :=
  fromKey (spot s 1904) (role (pointers base s) s.mem.read8) d

def target (base : Address) (s : State) (d : Direction) := dest (pointers base s) d

structure Held (base : Address) (s t : State) (done : List UInt8) : Prop where
  data : Prepared (bottom s) 2112 (pointers base s) (count s) s.mem.read8 t.mem.read8 (spot s 1904) done
  live : t.status = .Running
  stable : Stable s t.mem
  sp : t.sp = spot s 1904
  conn : reg t 19 = reg s 19
  space : reg t 20 = reg s 19+344
  client : reg t 21 = spot s 1904
  server : reg t 22 = spot s 1952

def next (base : Address) (s : State) (done : List UInt8) (d : Direction) :=
  done ++ material (input (pointers base s) (count s) s.mem.read8) d

structure ForCopy (base : Address) (s t : State) (done : List UInt8) (d : Direction) (ret : Nat) : Prop where
  held : Held base s t done
  pc : t.pc = copyPC base
  lr : reg t 30 = atByte base ret
  dest : reg t 0 = target base s d
  src : reg t 1 = source base s d
  ptr : reg t 2 = spot s 2096
  amount : t.mem.read64 (spot s 2096) = 48

theorem Stable.copy (h : Stable s m) (e : Entry os base s) (r : CopyCode base s) :
    Quic.Copy.ARM64.HasImage (copyPC base) m := by
  intro i
  have fit : i.val < 14 := i.isLt
  obtain ⟨al,exec,read⟩ := r.loaded i
  let a := Quic.Copy.ARM64.site (copyPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (copyPC base) (4*i.val+j) from plus _ _ _]
    exact h.clearRead e (r.separate _ (by omega))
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


def copyLog (base : Address) (s : State) (d : Direction) :=
  expectedTrace (copyPC base) (target base s d) (source base s d) (spot s 2096) 48

theorem ForCopy.run (h : ForCopy base s t done d ret) (e : Entry os base s) (r : CopyCode base s)
    (atPos : 272 + done.length = d.start) :
    ∃ u, Executes (copyPC base) (copyLog base s d) t u ∧ u.pc = atByte base ret ∧
      Held base s u (next base s done d) := by
  have sr : getSrc t = source base s d := h.src
  have pc := h.pc
  have k := h.held.stable.keep
  have img := h.held.stable.copy e r
  have arg : getCount t = spot s 2096 := h.ptr
  have dst : getDst t = target base s d := h.dest
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact k.readable _ _ (e.stackRead 2096 8 (by decide))
  have len : (t.mem.read64 (getCount t)).toNat = 48 := by rw [arg,h.amount];rfl
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [sr,dst,len]
    intro i j fit
    constructor
    · apply k.readable
      let index := (side (role (pointers base s) s.mem.read8) d).start
      have bound : index ≤ 48 := Quic.InitialDerive.sideBound _
      change s.mem.canRead (atByte (atByte (atByte (bottom s) 1904) index) i) j = true
      rw [plus,plus]
      exact e.stackRead _ _ (by omega)
    · rw [Quic.MessageHash.ARM64.writable k]
      have addr : target base s d = atByte (reg s 19+616) (d.start-272) := by
        change atByte (reg s 19+344) d.start = _
        cases d <;> unfold atByte <;> rw [BitVec.add_assoc,BitVec.add_assoc] <;> rfl
      rw [addr]
      change s.mem.canWrite (atByte (atByte (reg s 19+616) (d.start-272)) i) j = true
      rw [plus]
      exact e.dstWrite _ _ (by cases d <;> simp only [Direction.start] <;> omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dst]
    intro i fit j hj eq
    apply (r.separate j hj).2.2
    change atByte (target base s d) i = offset (copyPC base) j at eq
    rw [← eq];exact e.buffers.keys d (inside (e.buffers.target d).bound fit)
  have fit : (target base s d).toNat + 48 ≤ 2^64 := (e.buffers.target d).bound
  have key := keySpan (i:=1904) e.stack (by decide) (role (pointers base s) s.mem.read8) d
  have apart : Quic.Copy.Separated (target base s d) (source base s d) 48 :=
    fun a hit x => (e.buffers.target d).apart a hit
      (Quic.InitialDerive.inStack (i:=1904) (j:=96) e.stack (by decide) _ (key.2 _ x))
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ pc h.held.live img read perm sep
    (by rw [dst,len];exact fit) (by rw [sr,len];exact key.1) (by rw [dst,sr,len];exact apart)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ pc h.held.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ pc h.held.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at data
  rw [len,dst] at cells
  have outside : ∀ a, ¬within (target base s d) 48 a → u.mem.cells a = t.mem.cells a := by
    intro a off
    apply cells
    rintro i hlt rfl
    exact off (inside fit hlt)
  refine ⟨u,run,rip.trans h.lr,h.held.data.transfer e.buffers e.stack (by decide) d atPos ?_ ?_,
    live,⟨h.held.stable.keep.trans ⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩,
    (congrArg State.sp frame.2).trans h.held.sp,?_,?_,?_,?_⟩
  · intro i hi
    change u.mem.read8 (atByte (target base s d) i) = _
    rw [data,if_pos (show Quic.Copy.Inside (target base s d) 48 _ from inside fit hi)]
    have diff : (atByte (target base s d) i).toNat - (target base s d).toNat = i := by
      rw [Quic.DeriveKeys.pos fit hi];omega
    rw [diff];rfl
  · intro a off
    simp only [Memory.read8,outside _ off]
  · intro a ha
    refine (outside a ?_).trans (h.held.stable.frame a ha)
    intro hit
    rcases ha with f|saved
    · exact f.2.2 (e.buffers.keys d hit)
    · apply (e.buffers.target d).apart a hit
      rw [within,e.low];have := e.room;omega
  · exact (frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans h.held.conn
  · exact (frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.held.space
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.held.client
  · exact (frame.1 22 (by decide) (by decide) (by decide) (by decide)).trans h.held.server

#print axioms ForCopy.run
end Quic.InitialInstall.ARM64
