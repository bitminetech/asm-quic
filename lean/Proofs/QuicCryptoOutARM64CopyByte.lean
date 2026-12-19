import Proofs.QuicCryptoOutARM64CopyTest
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 950000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def copyByteLog (p : Buffers) (x : Input) (i : Nat) : List Event :=
  [⟨p.entry + 208, 4, [(.read, cursor p.msg i,1)]⟩,
   ⟨p.entry + 212, 4, [(.write, cursor (buffer p x) i,1)]⟩,
   ⟨p.entry + 216, 4, []⟩,
   ⟨p.entry + 220, 4, []⟩]

theorem copyByteScope (e : Loaded load a) (go : a.x.Proceed) {i : Nat} (hi : i < a.x.request.count) :
    Scoped os.profile a.b (copyByteLog a.b a.x i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  have w := e.input.window go
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, cursor a.b.msg i,1) from (.inr (.inl (w.sourceAt g hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, cursor (buffer a.b a.x) i,1) from (.inl (w.byte g hi).1)))) ?_
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyByte (e : Loaded load a) {i : Nat} (c : Loop a s 208 i)
    (hi : i < a.x.request.count) :
    ∃ z, Runs a (copyByteLog a.b a.x i) s z ∧ Loop a z 200 (i+1) := by
  have g := e.geometry
  have w := e.input.window c.good
  have src := (w.sourceAt g hi).1
  have hit := w.hit g hi
  have h := c.base
  have p := h.here
  have val := e.input.sourceByte g c.good hi p.frame.outside
  let u53 := op386b6acc s
  have r52 := site52 e p (by rw [c.msg,c.index];exact p.frame.read e _ _ (.inr (.inl src)))
  have p53 : At a u53 212 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have dest : reg u53 9 = buffer a.b a.x := c.dest
  have index : reg u53 11 = BitVec.ofNat 64 i := c.index
  let u54 := op382b692c u53
  have r53 := site53 e p53 (by rw [dest,index];exact p.frame.write e _ _ (.inl (w.byte g hi).1))
  have stored : u54.mem = s.mem.write8 (cursor (buffer a.b a.x) i)
      ((a.x.msg i).toBitVec) := by
    have value : s.mem.read8 (cursor a.b.msg i) = (a.x.msg i).toBitVec := by
      rw [←val]
      exact congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address s.mem (cursor a.b.msg i)).symm
    change s.mem.write8 (reg s 9+reg s 11) (((s.mem.read8 (reg s 22+reg s 11)).setWidth 64).setWidth 8) = _
    rw [c.dest,c.index,c.msg]
    unfold cursor at value ⊢
    rw [value];simp
  have byte : ByteWrite (bytes s.mem) (bytes u54.mem) (cursor (buffer a.b a.x) i) (a.x.msg i) := by
    rw [stored]
    exact byteWrite _ _ _
  have p54 : At a u54 216 := by
    refine ⟨?_,p.live,p.frame.extend ?_⟩
    · change u53.pc + 4 = _
      rw [p53.pc,BitVec.add_assoc];rfl
    · rw [stored];exact byteFrame _ hit _
  let u55 := op9100056b u54
  have r54 := site54 e p54
  have p55 : At a u55 220 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change u54.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := op17fffffb u55
  have r55 := site55 e p55
  have run := r52.append (r53.append (r54.append (r55)))
  simp only [observe,List.cons_append,List.nil_append,c.msg,c.index,dest,index] at run
  have atHead : At a u56 200 := by
    refine ⟨?_,p.live,p54.frame⟩
    change u55.pc + (-20) = _
    rw [p55.pc]
    bv_omega
  have same := byte.bank hit g
  have bank := h.bank.keep (m := bytes u54.mem) (fun j hj => same _ (save_cell e j hj).read)
  refine ⟨u56,run,⟨atHead,h.sp,bank,h.vector,h.thread,h.fpsr,h.reserved,h.x25,h.x26,h.x27,h.x28⟩,c.good,w.store g hi c.data byte,
    c.slot,c.msg,c.count,c.dest,c.total,?_⟩
  change reg s 11 + 1 = _
  rw [c.index,BitVec.ofNat_add]
  rfl

end Quic.CryptoOut.ARM64
