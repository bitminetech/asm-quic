import Proofs.QuicStreamLostARM64First
import Proofs.QuicStreamDropRxARM64Memory
import Proofs.QuicDerSigGetARM64Memory
import Proofs.QuicHeapAllocARM64Effect
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

open Quic.HistoryReserve.Registered (putOther put)
open Quic.CrxTouches.Registered (Obs)
theorem profileStack (os : OS) : os.profile.stack = 0 := by cases os <;> rfl

theorem stackFrame (os : OS) (b : Buffers) : b.stack os.profile = frame b := by cases os <;> rfl

theorem read8View (m : Memory) (a : Address) (fit : a.toNat + 8 ≤ 2^64) :
    m.read64 a = BitVec.ofNat 64 (readLE (bytes m) a.toNat 8) := by
  unfold bytes
  rw [HeapAlloc.ARM64.le64 m a fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem putView (m : Memory) (a v : Address) (fit : a.toNat + 8 ≤ 2^64) :
    bytes (m.write64 a v) = put (bytes m) a v.toNat := by
  unfold bytes
  have h := HeapAlloc.ARM64.write64_bytes m a.toNat v fit
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  funext j
  have eq := congrFun h j
  rw [eq,put,Write.apply]
  dsimp only
  split
  · rename_i hit
    apply UInt8.toNat_inj.mp
    have lt : j-a.toNat < 8 := by omega
    simp [EthLib.Base.ByteOrder.toLE,Vector.getD,lt,Nat.shiftRight_eq_div_pow]
  · rfl

def savedValue (s : State) (i : Nat) := reg s (BitVec.ofNat 5 (if i < 2 then i+29 else i+17))

abbrev View (c : Call os) (data : Bytes) (n : Nat) (s : State) :=
  MemoryView c.d (savedValue c.s) data n (bytes s.mem)

structure Ready (c : Call os) (data : Bytes) (s : State) : Prop where
  view : View c data 12 s
  permission : Permission c.d.b s.mem
  frame : Frame c s
  live : s.status = .Running
  sp : s.sp = fp c.d.b
  vectors : s.vregs = c.s.vregs
  platform : reg s 18 = reg c.s 18 ∧ s.regs.read 31 = c.s.regs.read 31

def At (c : Call os) (data : Bytes) (i : Nat) (s : State) :=
  Ready c data s ∧ s.pc = address c.d.b.entry i

variable {data : Bytes} {n : Nat}

theorem frameIs (os : OS) (b : Buffers) : b.frame os.profile = frame b := by cases os <;> rfl

theorem byteAt (m : Memory) (v : Address) :
    bytes m v.toNat = UInt8.ofBitVec (m.read8 v) := by
  simp only [bytes,HeapAlloc.ARM64.bytes,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem View.outside (h : View c data n s) (v : Address)
    (ram : ¬ c.d.b.ram.Contains v) (stack : ¬ (frame c.d.b).Contains v) :
    s.mem.read8 v = c.s.mem.read8 v := by
  rw [← frameIs os] at stack
  have eq := h.frame v ram stack
  rw [← c.data] at eq
  rw [byteAt,byteAt] at eq
  exact congrArg UInt8.toBitVec eq

theorem View.saved (h : View c data n s) {j : Nat} (small : j < n) :
    s.mem.read64 (savedAt c.d j) = savedValue c.s j := by
  rw [read8View _ _ (savedFits c.d (Nat.lt_of_lt_of_le small h.bound)),h.stack _ small]
  simp

open Quic.StreamDropRx.ARM64 (MemoryFrame)

def mutableByte (b : Buffers) (x : Address) := b.ram.Contains x ∨ (frame b).Contains x

theorem Frame.memory (h : Frame c s) : MemoryFrame (mutableByte c.d.b) c.s.mem s.mem :=
  ⟨fun x out => h.1 x (fun z => out (.inl z)) (fun z => out (.inr z)),h.2.1,h.2.2⟩

theorem Frame.extend {allowed : Address → Prop} (h : Frame c s)
    (pres : MemoryFrame allowed s.mem t.mem)
    (sub : ∀ v, allowed v → mutableByte c.d.b v) : Frame c t :=
  ⟨fun x ram stack => (pres.outside x (fun hit => (sub x hit).elim ram stack)).trans
    (h.1 x ram stack), fun x => (pres.perm x).trans (h.2.1 x),
    fun x w read => pres.readable x w (h.2.2 x w read)⟩

theorem textApart (c : Call os) {r : Region} (mem : r ∈ [c.d.b.code os.profile,c.d.b.callee os.profile]) {i : Nat}
    (hi : i < r.size) : ¬ mutableByte c.d.b (Offset r.base i) := by
  have v := c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)
  have inside := HeapAlloc.Registered.offset_in v.1 (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  have apart := v.2.2.2.1
  rw [stackFrame] at apart
  exact fun bad => bad.elim (fun a => v.2.1 _ a inside) (fun b => apart _ b inside)

theorem Frame.permits (h : Frame c s) : Permission c.d.b s.mem := by
  have fr := h.memory
  have grant := c.grants
  refine ⟨?_,?_,
    fun v w f => fr.readable _ _ (grant.ramRead v w f),
    fun v w f => (fr.writeable _ _).trans (grant.ramWrite v w f),
    fun v w f => fr.readable _ _ (grant.input v w f),
    fun v w f => fr.readable _ _ (grant.stackRead v w f),
    fun v w f => (fr.writeable _ _).trans (grant.stackWrite v w f)⟩
  · intro i
    obtain ⟨align,exec,got⟩ := grant.caller i
    refine ⟨align,(fr.executable _ _).trans exec,?_⟩
    rw [← got,fr.read32]
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply textApart (r := c.d.b.code os.profile) c List.mem_cons_self
    have bound : i.val < 36 := i.isLt
    rw [codeSize];omega
  · intro i
    obtain ⟨align,exec,got⟩ := grant.callee i
    refine ⟨align,(fr.executable _ _).trans exec,?_⟩
    rw [← got,fr.read32]
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply textApart (r := c.d.b.callee os.profile) c (by simp)
    have bound : i.val < 92 := i.isLt
    have len : (c.d.b.callee os.profile).size = 368 := by cases os <;> rfl
    rw [len];omega

theorem tick {i : Nat} {op : Instr} {e : Event} (hi : i < words.length)
    (pc : s.pc = address c.d.b.entry i) (live : s.status = .Running)
    (loaded : HasImage c.d.b.entry s.mem) (decoded : instruction i = op)
    (obs : observe s op = e) (safe : Safe c.d.b e)
    (exec : (program c.d.b.entry).evalInst op s = t) :
    Route c s [e] t := by
  subst t e op
  refine .one (i := ⟨i,hi⟩) pc live ?_ safe
  rw [pc]
  exact fetchAt loaded ⟨i,hi⟩

theorem advancePC {i j : Nat} (pc : s.pc = Offset c.d.b.entry i) (next : i+4 = j) :
    s.advancePC = s.setPC (Offset c.d.b.entry j) := by
  change s.setPC (s.pc+4) = _
  subst j
  rw [pc,Offset,Offset,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem Route.cons {head : Event} {tail} (step : Route c s [head] u) (after : Route c u tail t) :
    Route c s (head::tail) t := .append step after

def set (s : State) (i : BitVec 5) (v : Address) := s.writeReg64 (.gpr i) v

theorem moveReg (base : Address) (s : State) (d r : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr r) .LSL 0) s =
    (set s d (reg s r)).advancePC := by
  simp [program,Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,set,reg,HeapAlloc.ARM64.reg]

theorem nextAddress (b : Address) (j : Nat) :
    address b j + 4 = address b (j+1) := by
  simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem spIs (h : Ready c data s) : s.sp = (c.d.b.stack os.profile).base := by
  rw [stackFrame];exact h.sp

theorem spOK (h : Ready c data s) : s.spAligned = true := by
  apply Quic.DerSigGet.ARM64.spAlignedOf
  rw [spIs h,stackAlign,profileStack]

theorem saveAddr (c : Call os) (j : Nat) :
    savedAt c.d j = Offset (fp c.d.b) (8*j) := by
  unfold savedAt slot
  rw [stackFrame,show savePos os.profile j = 8*j by cases os <;> rfl];rfl

theorem onStack (c : Call os) {i w : Nat} (fit : i+w ≤ 128) (pos : 0 < w) :
    inside (frame c.d.b) (Offset (fp c.d.b) i) w :=
  HeapAlloc.Registered.inside_offset (r := frame c.d.b)
    (by rw [← stackFrame os];exact c.d.valid.frame) fit pos

theorem reloaded {data : Bytes} (h : Ready c data s) {j : Nat} (hj : j < 12) :
    s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j)) = savedValue c.s j := by
  rw [h.sp];exact (saveAddr c j ▸ h.view.saved hj : s.mem.read64 (Offset (fp c.d.b) (8*j)) = _)

open Quic.HeapAlloc.ARM64 (addCarry)

end Quic.StreamLoss.ARM64
