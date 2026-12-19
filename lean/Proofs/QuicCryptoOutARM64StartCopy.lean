import Proofs.QuicCryptoOutARM64WriteByte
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
set_option maxHeartbeats 900000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Loop (a : Invocation os) (s : State) (pc i : Nat) : Prop where
  base : Base a s pc
  good : a.x.Proceed
  data : Mirror a.b.extent (view (bytes s.mem) a.b.state) (copied a.x i)
  slot : reg s 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot
  msg : reg s 22 = a.b.msg
  count : reg s 23 = BitVec.ofNat 64 a.x.request.count
  dest : reg s 9 = buffer a.b a.x
  total : reg s 10 = BitVec.ofNat 64 (a.x.queued + a.x.request.count)
  index : reg s 11 = BitVec.ofNat 64 i

def startCopyLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 176, 4, [(.read, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, [(.read, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 188, 4, []⟩,
   ⟨p.entry + 192, 4, []⟩,
   ⟨p.entry + 196, 4, []⟩]

theorem startCopyScope (e : Loaded load a) :
    Scoped os.profile a.b (startCopyLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  obtain ⟨f,q,_⟩ := e.input.slots g
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from (.inr (.inr (.inl f.hit)))))) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from (.inr (.inr (.inl q.hit)))))) ?_
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startCopy (e : Loaded load a) (d : Recorded a s) :
    ∃ z, Runs a (startCopyLog a.b a.x.request.slot) s z ∧ Loop a z 200 0 := by
  have h := d.held
  have c := d.base
  have p := c.here
  obtain ⟨f,q⟩ := e.input.recordedWords e.geometry d.good d.data
  have ready : Mirror a.b.extent (view (bytes s.mem) a.b.state) (copied a.x 0) := by
    rw [copiedZero];exact d.data
  have payload : s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.slot) = BitVec.ofNat 64 a.x.destination :=
    (read_word _ _ f.fit).trans f.value
  have queued : s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) = BitVec.ofNat 64 a.x.queued :=
    (read_word _ _ q.fit).trans q.value
  let u45 := opf94002a9 s
  have r44 := site44 e p (by rw [h.slot];exact p.frame.read e _ _ f.scope)
  have p45 : At a u45 180 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u46 := op8b090269 u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := opf94006aa u46
  have r46 := site46 e p46 (by change s.mem.canRead (reg s 21+8) 8 = true;rw [h.slot];exact p.frame.read e _ _ q.scope)
  have p47 : At a u47 188 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := op8b0a0129 u47
  have r47 := site47 e p47
  have p48 : At a u48 192 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let u49 := op8b17014a u48
  have r48 := site48 e p48
  have p49 : At a u49 196 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 := opd280000b u49
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change u49.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have run := r44.append (r45.append (r46.append (r47.append (r48.append (r49)))))
  have second : reg u46 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot := h.slot
  simp only [observe,h.slot,second,List.cons_append,List.nil_append] at run
  refine ⟨u50,run,⟨p50,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,d.good,ready,h.slot,h.msg,h.count,?_,?_,rfl⟩
  · change reg s 19 + s.mem.read64 (reg s 21) + s.mem.read64 (reg s 21+8) = _
    rw [h.state,h.slot,payload,queued];rfl
  · change s.mem.read64 (reg s 21+8) + reg s 23 = _
    rw [h.slot,queued,h.count,BitVec.ofNat_add]

end Quic.CryptoOut.ARM64
