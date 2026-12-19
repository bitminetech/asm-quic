import Proofs.QuicCryptoOutX86CopyByte
import Proofs.QuicCryptoOutDecision
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 800000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def iterations (p : Buffers) (x : Input) (i : Nat) : Nat → List Event
  | 0 => copyTestLog p
  | n+1 => (copyTestLog p ++ copyByteLog p x i) ++ iterations p x (i+1) n

theorem iterationsLength (p : Buffers) (x : Input) (i n : Nat) :
    (iterations p x i n).length = 2 + 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [iterations,List.length_append,ih]
    change 6 + _ = _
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

theorem copyAll (e : Loaded load a) {i n : Nat} (c : Loop a s 203 i)
    (remaining : i+n = a.x.request.count) :
    ∃ t, Runs a (iterations a.b a.x i n) s t ∧ Scoped os.profile a.b (iterations a.b a.x i n) ∧
      Loop a t 224 a.x.request.count := by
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
  [⟨p.entry + 224, 5, [(.write, p.state + BitVec.ofNat 64 slot+8,8)]⟩]

theorem publishScope (e : Loaded load a) :
    Scoped os.profile a.b (publishLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  have f := (e.input.slots g).2.1
  refine Scoped.cons (g.observed (d := 224) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from .inl f.hit))) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (c : Loop a s 224 a.x.request.count) :
    ∃ z, Runs a (publishLog a.b a.x.request.slot) s z ∧ Base a z 229 ∧
      Mirror a.b.extent (view (bytes z.mem) a.b.state) a.x.answer.state := by
  have h := c.base
  have p := h.here
  have f := (e.input.slots e.geometry).2.1
  let z := op49894c2408 s
  have r := site55 e p
  have store : z.mem = s.mem.writeSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) (BitVec.ofNat 64 (a.x.queued + a.x.request.count)) := by
    change s.mem.writeSize .q (s.regs.r12+8) (s.regs.rcx) = _
    rw [c.slot,c.total]
  obtain ⟨fr,mem⟩ := store_at e p.frame (.inl f.hit) store
  have pc : At a z 229 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.slot,Bool.false_eq_true,if_false,
    show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _] at r
  obtain ⟨data,same⟩ := e.input.publish e.geometry c.good c.data (n := bytes z.mem) mem
  have bank := h.bank.keep (m := bytes z.mem) (fun j hj => same _ (save_cell e j hj).read)
  exact ⟨z,r,⟨pc,h.sp,bank,h.ambient,h.r14,h.r15⟩,data⟩

def finishLog (b : Buffers) (x : Input) :=
  (startCopyLog b x.request.slot ++ iterations b x 0 x.request.count) ++
    (publishLog b x.request.slot ++ (sentLog b ++ exitLog b))

theorem finishPublic (b : Buffers) {x y : Input} (h : Public x y) : finishLog b x = finishLog b y := by
  unfold finishLog
  rw [iterationsPublic b h,h.request]

theorem finishCopy (e : Loaded load a) (d : Recorded a s) :
    ∃ t, Route engine os.profile a.b (children a) ((finishLog a.b a.x).map Observation.step) s t ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state t := by
  obtain ⟨u,r,c⟩ := startCopy e d
  obtain ⟨v,q,grants,f⟩ := copyAll e (n := a.x.request.count) c (Nat.zero_add _)
  obtain ⟨w,k,base,out⟩ := publish e f
  obtain ⟨t,last,done⟩ := sentExit e base out
  have status : a.x.answer.status = 0 := by rw [Input.accepted d.good]
  rw [status]
  exact ⟨t,.block ((r.append q).append (k.append last))
    (((startCopyScope e).append grants).append
      ((publishScope e).append ((sentScope e).append (exitScope e)))),done⟩

end Quic.CryptoOut.X86_64
