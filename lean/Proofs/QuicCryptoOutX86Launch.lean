import Proofs.QuicCryptoOutX86Pack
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
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def launchLog (p : Buffers) : List Event :=
  [⟨p.entry + 86, 3, []⟩,
   ⟨p.entry + 89, 5, []⟩,
   ⟨p.entry + 94, 5, []⟩,
   ⟨p.entry + 99, 5, [(.write, frameBase p-8,8)]⟩]

theorem launchScope (e : Loaded load a) :
    Scoped os.profile a.b (launchLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 86) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 89) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 94) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 99) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b-8,8) from .inr (nested_cell e).1.write))) ?_
  exact Scoped.empty


theorem nestedData (e : Loaded load a) (d : Packed a s)
    (w : Address) (store : t.mem = s.mem.writeSize .q (frameBase a.b-8) w) :
    Framed a t ∧ Staged os.profile a.b (bytes t.mem) a.x.arena ∧ Bank a (bytes t.mem) ∧
      t.mem.readSize .q (frameBase a.b-8) = w := by
  obtain ⟨cell,below⟩ := nested_cell e
  obtain ⟨f,eq⟩ := store_at e d.base.here.frame (.inr cell.write) store
  unfold buffers at below
  have orig : View a.b (bytes s.mem) (bytes s.mem) := fun _ _ => rfl
  have kept := (orig.stack e.geometry cell.read w).region e.geometry.state (.inr (.inl rfl))
  refine ⟨f,⟨d.stage.heap,?_,?_⟩,?_,?_⟩
  · rw [eq];exact fun i hi => (kept i hi).trans (d.stage.state i hi)
  · rw [eq,wordPreserved _ _ _ _ (.inl ?_)]
    · exact d.stage.amount
    · rw [below,e.geometry.request.2.1,frame_eq _ os];omega
  · rw [eq]
    exact d.held.bank.store e (.inl (Nat.le_of_eq below)) _
  · rw [read_word _ _ cell.fit,eq,wordWritten]

theorem launch (e : Loaded load a) (d : Packed a s) :
    ∃ t, Runs a (launchLog a.b) s t ∧ InCall a t := by
  have c := d.held
  have h := d.base
  have p := h.here
  let u23 := op4889df s
  have r22 := site22 e p
  have p23 : At a u23 89 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u24 := op488d742410 u23
  have r23 := site23 e p23
  have p24 : At a u24 94 := by
    refine ⟨?_,p23.live,p23.frame⟩
    change u23.rip + 5 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := op488d542418 u24
  have r24 := site24 e p24
  have p25 : At a u25 99 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.rip + 5 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have run := r22.append (r23.append (r24))
  simp only [observe,p.pc,p23.pc,p24.pc,List.cons_append,List.nil_append] at run
  let t := ope848acffff u25
  have target : u25.rip + 5 + (-21432) = a.b.alloc := by rw [p25.pc];exact alloc_target e
  have call := site25 e p25 (by rw [target];exact alloc_canonical e)
  have sp : u25.regs.rsp = frameBase a.b := h.sp
  simp only [observe,p25.pc,sp] at call
  obtain ⟨frame,stage,bank,link⟩ := nestedData e d (u25.rip+5) (t := t) (by rw [←sp];rfl)
  have rq : t.regs.rsi = a.b.allocRequest os.profile := by
    change s.regs.rsp + 16 = _
    rw [h.sp,requestAddr]
  have out : t.regs.rdx = a.b.allocRequest os.profile + 8 := by
    change s.regs.rsp + 24 = _
    rw [h.sp,outputAddr]
  refine ⟨t,run.append call,⟨frame,p.live,target,?_,c.state,rq,out,?_⟩,stage,bank,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩
  · rw [link,p25.pc,BitVec.add_assoc];rfl
  · change u25.regs.rsp - 8 = _
    rw [sp]

end Quic.CryptoOut.X86_64
