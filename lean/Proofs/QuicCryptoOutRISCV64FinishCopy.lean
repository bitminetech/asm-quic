import Proofs.QuicCryptoOutRISCV64CopyByte
import Proofs.QuicCryptoOutDecision
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def iterations (p : Buffers) (x : Input) (i : Nat) : Nat → List Event
  | 0 => copyTestLog p
  | n+1 => (copyTestLog p ++ copyByteLog p x i) ++ iterations p x (i+1) n

theorem iterationsLength (p : Buffers) (x : Input) (i n : Nat) :
    (iterations p x i n).length = 1 + 7*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [iterations,List.length_append,ih]
    change 7 + _ = _
    omega

theorem iterationsPublic (p : Buffers) {x y : Input} (h : Public x y) (i n : Nat) :
    iterations p x i n = iterations p y i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq : buffer p x = buffer p y := by
      unfold buffer Input.destination
      rw [h.payload,h.pointer,h.queued]
    rw [iterations,iterations,ih]
    simp only [copyByteLog,eq]

theorem copyAll (e : Loaded load a) {i n : Nat} (c : Loop a s 158 i)
    (remaining : i+n = a.x.request.count) :
    ∃ t, Runs a (iterations a.b a.x i n) s t ∧ Scoped .linuxRV a.b (iterations a.b a.x i n) ∧
      Loop a t 182 a.x.request.count := by
  induction n generalizing s i with
  | zero =>
    rw [Nat.add_zero] at remaining
    subst i
    obtain ⟨t,r,d⟩ := copyTest e c (Nat.le_refl _)
    rw [if_pos rfl] at d
    exact ⟨t,r,copyTestScope e,d⟩
  | succ n ih =>
    have hi : i < a.x.request.count := by omega
    obtain ⟨u,r,d⟩ := copyTest e c (Nat.le_of_lt hi)
    rw [if_neg (Nat.ne_of_lt hi)] at d
    obtain ⟨v,q,f⟩ := copyByte e d hi
    obtain ⟨t,last,scope,done⟩ := ih f (by omega)
    exact ⟨t,(r.append q).append last,
      ((copyTestScope e).append (copyByteScope e c.good hi)).append scope,done⟩

def publishLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 182, 4, [(.write, p.state + BitVec.ofNat 64 slot+8,8)]⟩]

theorem publishScope (e : Loaded load a) :
    Scoped .linuxRV a.b (publishLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  have f := (e.input.slots g).2.1
  refine Scoped.cons (g.observed (d := 182) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from .inl f.hit))) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (c : Loop a s 182 a.x.request.count) :
    ∃ z, Runs a (publishLog a.b a.x.request.slot) s z ∧ Base a z 186 ∧
      Mirror a.b.extent (view (bytes a z) a.b.state) a.x.answer.state := by
  have h := c.base
  have p := h.here
  have f := (e.input.slots e.geometry).2.1
  rw [e.caller] at p
  have see : reg s .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : s.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := c.slot
    simp [reg,val]
  have wr : canWrite a.b (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) 8 := ⟨by decide,f.aligned,.inl f.hit⟩
  obtain ⟨r,pc⟩ := one_store8 e p (by decide) (base := 19) (src := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ c.slot c.total 8 rfl rfl wr f.aligned
  let z := storeStep load.actualEntry 182 s (a.physical (a.b.state + BitVec.ofNat 64 a.x.request.slot+8)) 8
    ((BitVec.ofNat 64 (a.x.queued + a.x.request.count)).setWidth 64)
  change At (a := a) load z 186 at pc
  obtain ⟨fr,mem⟩ := store_at e (s := s) h.framed pc.frame wr
    (w := BitVec.ofNat 64 (a.x.queued + a.x.request.count)) (off := 182) rfl
  simp only [observe,e.width,see] at r
  obtain ⟨data,same⟩ := e.input.publish e.geometry c.good c.data (n := bytes a z) mem
  have bank := h.bank.keep (m := bytes a z) (fun j hj => same _ (save_cell e j hj).read)
  refine ⟨z,?_,⟨?_,h.sp.storeKeep,bank,fr⟩,data⟩
  · unfold publishLog;rw [e.entry];exact r
  · rw [e.caller];exact pc

def finishLog (b : Buffers) (x : Input) :=
  (startCopyLog b x.request.slot ++ iterations b x 0 x.request.count) ++
    (publishLog b x.request.slot ++ (sentLog b ++ exitLog b))

theorem finishPublic (b : Buffers) {x y : Input} (h : Public x y) : finishLog b x = finishLog b y := by
  unfold finishLog
  rw [iterationsPublic b h,h.request]

theorem finishCopy (e : Loaded load a) (d : Recorded a s) :
    ∃ t, Route engine .linuxRV a.b (children a) ((finishLog a.b a.x).map Observation.step) s t ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state t := by
  obtain ⟨u,r,c⟩ := startCopy e d
  obtain ⟨v,q,grants,f⟩ := copyAll e (n := a.x.request.count) c (Nat.zero_add _)
  obtain ⟨w,k,base,out⟩ := publish e f
  obtain ⟨t,last,done⟩ := sentExit e base out
  have status : a.x.answer.status = 0 := by rw [Input.accepted d.good]
  rw [status]
  exact ⟨t,.block ((r.append q).append (k.append last)).path
    (((startCopyScope e).append grants).append
      ((publishScope e).append ((sentScope e).append (exitScope e)))),done⟩

end Quic.CryptoOut.RISCV64
