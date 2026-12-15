import Proofs.QuicStreamLostX86_64First
import Proofs.QuicHeapAllocX86Entry
import Proofs.QuicHeapAllocX86Memory
import Proofs.QuicRd8X86_64
import X86.Theorems
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open Quic.HistoryReserve.Registered (putOther put)
open Quic.CrxTouches.Registered (Obs)
theorem profileStack (os : OS) : os.profile.stack = 8 := by cases os <;> rfl
theorem stackFrame (os : OS) (b : Buffers) : b.stack os.profile = stack b := by cases os <;> rfl

theorem read8View (m : Mem) (a : Val) (fit : a.toNat + 8 ≤ 2^64) :
    m.readSize .q a = BitVec.ofNat 64 (readLE (bytes m) a.toNat 8) := by
  unfold bytes
  rw [HeapAlloc.X86_64.le8 m a fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem putView (m : Mem) (a v : Val) (fit : a.toNat + 8 ≤ 2^64) :
    bytes (m.writeSize .q a v) = put (bytes m) a v.toNat := by
  unfold bytes
  funext j
  have eq := HeapAlloc.X86_64.write8_bytes m a.toNat v j fit
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [eq,put,Write.apply]
  dsimp only
  split
  · rename_i hit
    exact (HeapAlloc.X86_64.toLE_shift 8 v _ (by omega)).symm
  · rfl

def savedValue (s : Cpu) : Nat → Val
  | 0 => s.regs.rbx
  | 1 => s.regs.rbp
  | 2 => s.regs.r12
  | 3 => s.regs.r13
  | 4 => s.regs.r14
  | _ => s.regs.r15

def localWord (c : Call os) (s : Cpu) (i : Nat) := s.mem.readSize .q (Offset (fp c.d.b) i)

abbrev View (c : Call os) (data : Bytes) (n : Nat) (s : Cpu) :=
  MemoryView c.d (savedValue c.s) data n (bytes s.mem)

structure Ready (c : Call os) (data : Bytes) (s : Cpu) : Prop where
  view : View c data 6 s
  code : Code c.d.b s.mem
  frame : Frame c s
  live : s.ms = none
  sp : s.regs.rsp = fp c.d.b
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s

def At (c : Call os) (data : Bytes) (i : Nat) (s : Cpu) :=
  Ready c data s ∧ s.rip = Offset c.d.b.entry i

variable {data : Bytes} {n : Nat}

theorem frameIs (os : OS) (b : Buffers) : b.frame os.profile = frame b := by cases os <;> rfl

theorem byteAt (m : Mem) (v : Address) :
    bytes m v.toNat = UInt8.ofBitVec (m.read v) := by
  simp only [bytes,HeapAlloc.X86_64.bytes,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem View.outside (h : View c data n s) (v : Address)
    (ram : ¬ c.d.b.ram.Contains v) (stack : ¬ (frame c.d.b).Contains v) :
    s.mem.read v = c.s.mem.read v := by
  rw [← frameIs os] at stack
  have eq := h.frame v ram stack
  rw [← c.data] at eq
  rw [byteAt,byteAt] at eq
  exact congrArg UInt8.toBitVec eq

theorem View.saved (h : View c data n s) {j : Nat} (small : j < n) :
    s.mem.readSize .q (savedAt c.d j) = savedValue c.s j := by
  rw [read8View _ _ (savedFits c.d (Nat.lt_of_lt_of_le small h.bound)),h.stack _ small]
  simp

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2.2
def off (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

theorem offsetFits (i : Fin encodings.length) : off i < 127 :=
  (by decide +kernel : ∀ j : Fin encodings.length, off j < 127) i

theorem tableBound (i : Fin encodings.length) : off i + (inst i).len ≤ body.length :=
  (by decide +kernel : ∀ j : Fin encodings.length, off j + (inst j).len ≤ body.length) i

def chunk (i : Fin encodings.length) :=
  (List.range (inst i).len).map (fun j => body[off i+j]!)

theorem lookup (i : Fin encodings.length) :
    encodings.find? (fun row => row.1 == off i) = some (off i,chunk i,inst i) :=
  (by decide +kernel : ∀ j : Fin encodings.length,
    encodings.find? (fun row => row.1 == off j) = some (off j,chunk j,inst j)) i

theorem fetchImage (b : Val) (s : Cpu) (i : Fin encodings.length)
    (img : Image b s.mem) (pc : s.rip = addr b (off i)) :
    fetchBody b s = some (inst i) := by
  have ptr : s.rip - b = BitVec.ofNat 64 (off i) := by rw [pc];unfold addr;bv_omega
  unfold fetchBody
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := offsetFits i;omega),lookup]
  have same : liveBytes s.mem s.rip (inst i).len = chunk i := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    have sum : addr (addr b (off i)) j = addr b (off i+j) := by
      simp [addr,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pc,sum,img _ (by omega)]
  simp only [same,beq_self_eq_true,if_true]

theorem View.atText (h : View c data n s) {r : Region}
    (mem : r ∈ [c.d.b.code os.profile,c.d.b.callee os.profile]) {i : Nat} (hi : i < r.size) :
    s.mem.read (addr r.base i) = c.s.mem.read (addr r.base i) := by
  have valid := c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)
  have present := contains valid.1 hi
  apply h.outside _ (fun z => valid.2.1 _ z present)
  intro z
  apply valid.2.2.2.1 _ _ present
  rw [stackFrame]
  exact ⟨z.1,Nat.lt_of_lt_of_le z.2 (Nat.add_le_add_left (by decide : 128 ≤ 136) _)⟩

theorem View.images (h : View c data n s) : Code c.d.b s.mem := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · exact (h.atText (r := c.d.b.code os.profile) (by simp) (i := i)
      (by rw [codeSize];exact hi)).trans (c.code.caller i hi)
  · have len : (c.d.b.callee os.profile).size = 298 := by cases os <;> rfl
    exact (h.atText (r := c.d.b.callee os.profile) (by simp) (i := i)
      (by rw [len];exact hi)).trans (c.code.callee i hi)

theorem View.link (h : View c data n s) : s.mem.readSize .q c.d.b.sp = c.d.b.ret := by
  refine Eq.trans ?_ c.link
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  have b : (stack c.d.b).base.toNat = c.d.b.sp.toNat-128 := by
    rw [← stackFrame os,stackNat,show frameSize os.profile = 128 by cases os <;> rfl]
  have top := c.d.valid.frame
  have low := c.d.valid.stack
  rw [stackFrame] at top
  rw [show frameSize os.profile = 128 by cases os <;> rfl] at low
  change (stack c.d.b).base.toNat + 136 ≤ 2^64 at top
  have endEq : c.d.b.sp.toNat + 8 ≤ 2^64 := by omega
  have nat : (addr c.d.b.sp j).toNat = c.d.b.sp.toNat+j := by
    simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : c.d.b.sp.toNat + j < 2^64)]
  have inside : (stack c.d.b).Contains (addr c.d.b.sp j) := by
    unfold Region.Contains;rw [b,nat];change _ ∧ _ < _+136;omega
  have sep := c.d.valid.separated.2.1
  rw [stackFrame] at sep
  apply h.outside _ (fun z => sep _ z inside)
  change ¬ ((stack c.d.b).base.toNat ≤ (addr c.d.b.sp j).toNat ∧
    (addr c.d.b.sp j).toNat < (stack c.d.b).base.toNat + 128)
  omega

theorem tick {i : Nat} {op : Instr} {e : Access} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.b.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (loaded : Image c.d.b.entry s.mem) (decoded : inst ⟨i,hi⟩ = op)
    (obs : observe s op = e) (safe : Safe c.d.b e)
    (exec : step op s = t) : Route c s [.caller e] t := by
  subst t e op
  refine .one ?_ live (fetchImage _ _ _ loaded pc) safe
  have mem : c.d.b.code os.profile ∈ [c.d.b.code os.profile,c.d.b.callee os.profile] := List.mem_cons_self
  have valid := (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  rw [codeSize] at valid
  rw [pc]
  exact inCode.mpr (contains valid (offsetFits ⟨i,hi⟩))

theorem Route.cons {head : Event} {tail} (step : Route c s [head] u) (after : Route c u tail t) :
    Route c s (head::tail) t := .append step after

theorem canonicalAt (c : Call os) (i : Nat) (hi : i < 127) :
    canonical (addr c.d.b.entry i) = true :=
  c.canonicalAddress (c.d.b.code os.profile) (by simp) _
    (contains (c.d.valid.loaded _ (by simp)).1 (by rw [codeSize];exact hi))

theorem saveAddr (c : Call os) (j : Nat) :
    savedAt c.d j = Offset (frame c.d.b).base (120-8*j) := by
  unfold savedAt slot
  rw [stackFrame,show savePos os.profile j = 120-8*j by cases os <;> rfl];rfl

theorem onStack (c : Call os) {i : Nat} (hi : i+8 ≤ 136) :
    inside (stack c.d.b) (Offset (frame c.d.b).base i) 8 :=
  HeapAlloc.Registered.inside_offset (r := stack c.d.b)
    (by rw [← stackFrame os];exact c.d.valid.frame) hi (by decide)

end Quic.StreamLoss.X86_64
