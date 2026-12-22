import Proofs.QuicReseedARM64Stage
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

theorem keepKey (a b : Reg) (o : Address) (base : Address) (s : State) :
    key (saveOther base s o a b) = key s := by
  unfold saveOther
  change key (if !s.spAligned then _ else _) = _
  split
  · rfl
  · change key (if !(s.mem.canWrite (s.sp+o) 8 && s.mem.canWrite (s.sp+o+8) 8) then _ else _) = _
    split <;> rfl

theorem keySaved (e : Entry base delta s) : key (savePrologue base s) = key s := by
  unfold savePrologue saveTail
  simp only [keepKey]
  have l : s.mem.canWrite (s.sp-96) 8 = true := by
    simpa [slotAddr,saved,offset] using e.saveW 0 (by decide)
  rw [save_first base s e.aligned l (e.saveW 1 (by decide))]
  rw [Quic.MessageHash.ARM64.op1_eq]
  rfl

variable {k n : Nat} {i : Instr} {m : Memory}

theorem Path.trans {xs ys} (h : Path base delta s xs t) (g : Path base delta t ys u) :
    Path base delta s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | next site pc live decoded _ ih => exact .next site pc live decoded (ih g)

theorem fetch (e : Entry base delta s) (k : Nat) (hk : k < 33)
    (d : Arm64.decode (words delta)[k]! = some i)
    (code : ∀ i < 132, m.cells (offset base i) = s.mem.cells (offset base i)) :
    (wrapper base delta).fetchMem m (offset base (4*k)) = some i := by
  have f := e.code.fetched (a:=base) (k:=k) hk d
  refine Eq.trans ?_ f
  apply fetch_agrees
  intro j hj
  rw [show offset base (4*k) + BitVec.ofNat 64 j = offset base (4*k+j) from plus _ _ _]
  exact code _ (by omega)

structure At (s t : State) (base : Address) (k n : Nat) : Prop where
  pc : t.pc = offset base (4*k)
  live : t.status = .Running
  sp : t.sp = block s
  keyEq : key t = key s
  entropyEq : entropy t = entropy s
  data : Staged s t.mem n

theorem At.align (h : At s t base k n) (e : Entry base delta s) : t.spAligned = true := by
  apply aligned
  rw [h.sp,blockNat e]
  have := spMod e;omega

theorem At.next (h : At s t base k n) : t.pc+4 = offset base (4*(k+1)) := by
  rw [h.pc,show 4*(k+1) = 4*k+4 by omega]
  exact plus base (4*k) 4

theorem At.run (h : At s t base k n) (e : Entry base delta s) (fit : 7 ≤ k ∧ k ≤ 25)
    (d : Arm64.decode (words delta)[k]! = some i)
    (step : (wrapper base delta).evalInst i t = u) :
    Path base delta t [observe t k] u := by
  rw [← step]
  refine .next fit h.pc h.live ?_ (.done _)
  rw [h.pc]
  exact fetch e k (by omega) d (fun j hj => h.data.away e (e.codeFree j hj).1)

theorem allocate (e : Entry base delta s) :
    let t := savePrologue base s
    Path base delta t [⟨base+28,4,[]⟩] (op7 t) ∧ At s (op7 t) base 8 0 := by
  let t := savePrologue base s
  obtain ⟨sp,_,x,st,pc⟩ := save_prologue base s e.aligned (alignSave e) e.saveW
  rw [e.pc] at pc
  have eq : (wrapper base delta).evalInst (.addSubImm .W64 .SUB .sp .sp 96 false) t = op7 t := op7_eq _ _
  have log : observe t 7 = ⟨base+28,4,[]⟩ := by simp only [observe,t,pc]
  have live := st.trans e.running
  have path : Path base delta t [observe t 7] (op7 t) := by
    rw [← eq]
    refine .next (by decide) pc live ?_ (.done _)
    unfold t
    rw [pc]
    exact fetch e 7 (by decide) (dec7 e) (fun j hj => (start e).away e (e.codeFree j hj).1)
  rw [log] at path
  refine ⟨path,?_,live,?_,keySaved e,x,start e⟩
  · change (savePrologue base s).pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  · change (savePrologue base s).sp-96 = _
    rw [sp,BitVec.sub_sub];rfl

end Quic.Reseed.ARM64
