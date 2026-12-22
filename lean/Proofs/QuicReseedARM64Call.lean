import Proofs.QuicReseedARM64Inputs
import Proofs.QuicReseedARM64Hash
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

structure Entered (s t : State) (base delta : Address) : Prop where
  pc : t.pc = shaPC base delta
  live : t.status = .Running
  sp : t.sp = block s
  lr : t.readReg64 .lr = base+100
  arg : t.readReg64 .x0 = block s
  dst : t.readReg64 .x1 = key s
  data : Staged s t.mem 11

theorem step {k : Nat} {i : Instr}
    (e : Entry base delta s) (h : Staged s t.mem 11) (fit : 7 ≤ k ∧ k ≤ 25)
    (pc : t.pc = offset base (4*k)) (live : t.status = .Running)
    (d : Arm64.decode (words delta)[k]! = some i)
    (act : (wrapper base delta).evalInst i t = u) :
    Path base delta t [observe t k] u := by
  rw [← act]
  refine .next fit pc live ?_ (.done _)
  rw [pc]
  exact fetch e k (by omega) d (fun j hj => h.away e (e.codeFree j hj).1)

def callLog (base : Address) : List Event := [⟨base+88,4,[]⟩,⟨base+92,4,[]⟩,⟨base+96,4,[]⟩]

theorem call (e : Entry base delta s) (h : At s t base 22 11) :
    ∃ u, Path base delta t (callLog base) u ∧ Entered s u base delta := by
  have r := h.run e (by decide) (dec22 e) (op22_eq _ _)
  let a := op22 t
  let b := op23 a
  have pc : a.pc = offset base (4*23) := h.next
  have pc' : b.pc = offset base (4*24) := by
    change a.pc+4 = _
    rw [pc];exact plus _ 92 4
  have w := step (t:=a) (k:=23) e h.data (by decide) pc h.live (dec23 e) (op23_eq _ _)
  have q := step (t:=b) (k:=24) e h.data (by decide) pc' h.live (dec24 e) (op24_eq _ _)
  simp only [observe,h.pc] at r
  simp only [observe,pc] at w
  simp only [observe,pc'] at q
  refine ⟨_,r.trans (w.trans q),?_,h.live,h.sp,?_,h.sp,h.keyEq,h.data⟩
  · change b.pc+delta = _
    rw [pc'];rfl
  · change b.pc+4 = _
    rw [pc',offset,BitVec.add_assoc];rfl

def prefixLog (base sp key entropy : Address) : List Event :=
  [⟨base+28,4,[]⟩] ++ (headerLog base sp ++ (inputLog base sp key entropy ++ callLog base))

theorem enter (e : Entry base delta s) :
    ∃ u, Path base delta (savePrologue base s)
      (prefixLog base (block s) (key s) (entropy s)) u ∧ Entered s u base delta := by
  obtain ⟨p,h⟩ := allocate e
  obtain ⟨a,q,f⟩ := headerPath e h
  obtain ⟨b,r,g⟩ := inputs e f
  obtain ⟨c,w,k⟩ := call e g
  exact ⟨c,p.trans (q.trans (r.trans w)),k⟩

theorem Entered.packed (h : Entered s t base delta) :
    Packed s.mem.read64 t.mem.read64 (key s) (entropy s) (block s) := h.data.words

theorem Entered.size (h : Entered s t base delta) : (message t).bytes.size = 64 := by
  rw [count,h.arg,h.packed.headers.2.2];rfl

theorem sameInputs {s' t' : State} (h : Entered s t base delta) (g : Entered s' t' base delta)
    (pub : Public s s') : Crypto.ARM64.Imported.SamePublicCall t t' := by
  have sp : block s = block s' := congrArg (fun x => x - 192) pub.1
  have k : key s = key s' := congrArg (fun x => x + 224) pub.2.1
  constructor
  · rw [h.arg,g.arg,sp]
  · rw [h.dst,g.dst,k]
  · rw [h.sp,g.sp,sp]
  · rw [h.lr,g.lr]
  · rw [h.arg,g.arg]
    exact h.packed.headers.2.1.trans g.packed.headers.2.1.symm

end Quic.Reseed.ARM64
