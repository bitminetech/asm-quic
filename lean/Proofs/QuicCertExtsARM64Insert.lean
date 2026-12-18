import Proofs.QuicCertExtsInserted
import Proofs.QuicCertExtsARM64HalfStore

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}

structure Posted (a : Invocation os) (s : State) (pc : Nat) (d : Target) (i start : Nat)
    (critical : Bool) : Prop where
  ready : Ready a s pc i (d.count+1)
  limit : reg s 22 = BitVec.ofNat 64 d.stop
  first : reg s 25 = BitVec.ofNat 64 d.pos
  widthWord : reg s 26 = BitVec.ofNat 64 d.width
  packedWord : reg s 28 = d.suffix
  criticalWord : reg s 27 = (if critical then 1 else 0)
  lo : reg s 4 = BitVec.ofNat 64 start
  hi : reg s 5 = BitVec.ofNat 64 d.stop

def insertLog (b : Buffers) (os : OS) (d : Target) : List Event :=
  [⟨b.entry + 540,4,[(.write,rowAt os.profile b d.count,2)]⟩,
   ⟨b.entry + 544,4,[(.write,rowAt os.profile b d.count + 2,2)]⟩,
   ⟨b.entry + 548,4,[]⟩]

theorem insertScope (e : Loaded load a) {d : Target} (cap : d.count < 292) :
    Scoped os.profile a.b (insertLog a.b os d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 540) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,rowAt os.profile a.b d.count,2) from .inr (cells g cap).1.scratch))) ?_
  refine Scoped.cons (g.observed (d := 544) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,rowAt os.profile a.b d.count + 2,2) from .inr (cells g cap).2.scratch))) ?_
  refine Scoped.cons (g.observed (d := 548) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem insert (e : Loaded load a) (c : Pending a s 540 d i critical)
    (vals : Values s 4 start d.stop) (cap : d.count < 292)
    (pos : d.pos < 2056) (len : d.width ≤ 2048) :
    ∃ t, Runs a (insertLog a.b os d) s t ∧ Inserted os.profile a.b (bytes s.mem) (bytes t.mem) d ∧
      Posted a t 552 d i start critical := by
  have b := c.ready
  have h := b.active
  obtain ⟨left,right⟩ := cells e.geometry cap
  have p := h.atPC
  have ptr135 : reg s 24 = rowAt os.profile a.b d.count := b.table
  have value135 : reg s 25 = BitVec.ofNat 64 d.pos := c.first
  let u136 := op79000319 s
  have r135 := site135 e p (by rw [ptr135];exact Framed.write e p.frame _ _ (.inr left.scratch))
  obtain ⟨fr135,mem135⟩ := putHalf e (t := u136) (k := d.pos) left (by omega) p.frame
    (by unfold u136 op79000319;rw [ptr135,value135])
  have p136 : At a u136 544 := by
    refine ⟨?_,p.live,fr135⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have ptr136 : reg u136 24 = rowAt os.profile a.b d.count := b.table
  have value136 : reg u136 26 = BitVec.ofNat 64 d.width := c.widthWord
  let u137 := op7900071a u136
  have r136 := site136 e p136 (by rw [ptr136];exact Framed.write e p136.frame _ _ (.inr right.scratch))
  obtain ⟨fr136,mem136⟩ := putHalf e (t := u137) (k := d.width) right (by omega) p136.frame
    (by unfold u137 op7900071a;rw [ptr136,value136])
  have p137 : At a u137 548 := by
    refine ⟨?_,p.live,fr136⟩
    change u136.pc + 4 = _
    rw [p136.pc,BitVec.add_assoc];rfl
  let u138 := op91001318 u137
  have r137 := site137 e p137
  have p138 : At a u138 552 := by
    refine ⟨?_,p137.live,p137.frame⟩
    change u137.pc + 4 = _
    rw [p137.pc,BitVec.add_assoc]
    rfl
  have run := r135.append (r136.append (r137))
  simp only [observe,ptr135,ptr136,List.cons_append,List.nil_append] at run
  have post : Inserted os.profile a.b (bytes s.mem) (bytes u138.mem) d := by
    change Inserted os.profile a.b (bytes s.mem) (bytes u137.mem) d
    rw [mem136,mem135]
    exact putRow _ _ _ pos len
  have bank := bank_update e h.bank (post.localChange cap)
  have live : Live a u138 552 := ⟨p138,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  refine ⟨u138,run,post,⟨live,b.base,b.pos,b.stop,?_⟩,c.limit,
    c.first,c.widthWord,c.packedWord,c.criticalWord,vals.firstWord,vals.lastWord⟩
  change reg s 24+4 = _
  rw [b.table];exact rowNext _ _ _

end Quic.CertExts.ARM64
