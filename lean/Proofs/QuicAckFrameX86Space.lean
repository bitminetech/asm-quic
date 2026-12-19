import Proofs.QuicAckFrameX86Delay

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

variable {bs : List UInt8}
def spaceLog (b : Buffers) : List Event :=
  [⟨b.entry + 154,2,[]⟩,
   ⟨b.entry + 156,5,[(.read,b.request+16,8)]⟩,
   ⟨b.entry + 161,2,[]⟩]

def timePC (x : Input) := if x.space = 2 then 163 else 193

theorem spaceStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p42 : At a s 154) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (spaceLog a.b) s t ∧ At a t (timePC x) ∧
      Accum a x 0 n bs t ∧ t.regs.rsi = 0 := by
  have w := h.spaceWord e.geometry (mem := bytes s.mem) (fun y hy => p42.frame.outside y hy)

  have value : s.mem.readSize .q (s.regs.rbp+16) = BitVec.ofNat 64 x.space := by
    rw [q.cursor.request,read_word _ _ w.fit,w.value]
  let u43 := op31f6 s
  have r42 := site42 e p42
  have p43 : At a u43 156 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change s.rip + BitVec.ofNat 64 2 = _
    rw [p42.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u44 := op48837d1002 u43
  have r43 := site43 e p43
  have p44 : At a u44 161 := by
    refine ⟨?_,p43.live,p43.frame⟩
    change u43.rip + BitVec.ofNat 64 5 = _
    rw [p43.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r44 := site44 e p44
  have path := r42.append (r43.append (r44))
  have keep : Accum a x 0 n bs u44 := q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

  have test : Cc.ne.eval u44.flags = decide (x.space ≠ 2) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+16)) 2 u43.flags) = _
    rw [cmpNE,value,spaceNat h.valid];rfl
  have request : u43.regs.rbp = a.b.request := q.cursor.request
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p42.pc,p43.pc,p44.pc,request] at path
  unfold op751e at path
  simp only [test,decide_eq_true_eq] at path
  by_cases app : x.space = 2
  · rw [timePC,if_pos app]
    simp only [if_neg (show ¬ x.space ≠ 2 from fun ne => ne app)] at path
    refine ⟨_,path,⟨?_,p44.live,p44.frame⟩,keep.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩
    change u44.rip + 2 = _
    rw [p44.pc,BitVec.add_assoc];rfl
  · rw [timePC,if_neg app]
    simp only [if_pos app] at path
    have addr : u44.rip + 2 + 30 = a.b.entry + BitVec.ofNat 64 193 := by
      rw [p44.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    have canon : canonical (u44.rip + 2 + 30) = true := by
      rw [addr];exact canonicalAt e (by decide)
    simp only [Cpu.setRipChecked,canon,if_true] at path
    exact ⟨_,path,⟨addr,p44.live,p44.frame⟩,keep.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩

theorem spaceScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (spaceLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold spaceLog
  refine Scoped.cons (g.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156) (w := 5) (by rw [len];decide) (by decide) (singleAccess ((h.spaceWord e.geometry (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 161) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
