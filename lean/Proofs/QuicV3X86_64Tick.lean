import Expected.QuicV3X86_64
import Proofs.QuicV3X86_64Decode
import Proofs.QuicV3Baseline
import Proofs.QuicLookupBounds
import Proofs.QuicStreamDropRxX86Memory

namespace Quic.V3.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

theorem codeWidth (c : Call os) : (c.d.a.code os.profile).size = 105 := by cases os <;> rfl

theorem progress (h : Route c s es t) :
    Prefix (advance c.d.a.entry) (fun q => q.rip = c.d.a.ret) s t := by
  induction h with
  | done => exact .done _
  | append _ _ x y => exact x.trans y
  | one inside live loaded _ _ =>
    refine .next (fun eq => c.d.ret (eq ▸ inside)) ?_ (.done _)
    simp [advance,live,loaded]

abbrev Kept (c : Call os) (s : Cpu) := MemoryFrame c.d.a.result.Contains c.s.mem s.mem

abbrev Index := Fin encodings.length
def inst (i : Index) := encodings[i.val].2.2
def off (i : Index) := encodings[i.val].1
def chunk (i : Index) :=
  (List.range (inst i).len).map (fun j => body[off i+j]!)

theorem offsetFits : ∀ i : Index, off i < 105 := by decide +kernel
theorem tableBound : ∀ i : Index, off i + (inst i).len ≤ body.length := by
  decide +kernel

theorem findEncoding : ∀ i : Index,
    encodings.find? (fun row => row.1 == off i) = some (off i,chunk i,inst i) := by
  decide +kernel

theorem fetchImage (f : Kept c s) (i : Index) (pc : s.rip = addr c.d.a.entry (off i)) :
    fetchBody c.d.a.entry s = some (inst i) := by
  have ptr : s.rip - c.d.a.entry = BitVec.ofNat 64 (off i) := by rw [pc];unfold addr;bv_omega
  unfold fetchBody
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := offsetFits i;omega),findEncoding]
  have img : Holds s.mem.read c.d.a.entry (Linked.text os.profile) := by
    intro j hj
    rw [f (atByte c.d.a.entry j) ((c.d.text ((c.d.a.code os.profile)) (by simp)).2.1 _
      (member (r := (c.d.a.code os.profile)) (i := j) (c.d.text _ (by simp)).1 hj))]
    exact c.loaded.code j hj
  rw [show Linked.text os.profile = body by cases os <;> rfl] at img
  have same : liveBytes s.mem s.rip (inst i).len = chunk i := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    have sum : addr (addr c.d.a.entry (off i)) j = atByte c.d.a.entry (off i+j) := by
      simp [addr,atByte,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pc,sum,img _ (by omega),getElem!_pos _ _ (by omega)]
  simp only [same,beq_self_eq_true,if_true]

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.a.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (f : Kept c s) (decoded : inst ⟨i,hi⟩ = op) (obs : observe s op = e)
    (exec : X86.step op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → CanRead os.profile c.d.a a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → CanWrite c.d.a a w) :
    Route c s [e] t := by
  subst t e op
  refine .one ?_ live (fetchImage f _ pc) rd wr
  rw [pc]
  exact member (r := (c.d.a.code os.profile)) (i := off ⟨i,hi⟩)
    (c.d.text ((c.d.a.code os.profile)) (by simp)).1 (by rw [codeWidth];exact offsetFits _)

theorem quiet {i : Nat} {op : Instr} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.a.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (f : Kept c s) (decoded : inst ⟨i,hi⟩ = op)
    (idle : observe s op = (s.rip,none,none)) (exec : X86.step op s = t) :
    Route c s [(addr c.d.a.entry (off ⟨i,hi⟩),none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) exec
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.V3.X86_64
