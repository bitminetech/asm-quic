import Proofs.QuicCertExtsInserted
import Proofs.QuicCertExtsX86HalfStore

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}

structure Posted (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) (i start : Nat)
    (critical : Bool) : Prop where
  ready : Ready a s pc i (d.count+1)
  limit : s.regs.r13 = BitVec.ofNat 64 d.stop
  first : s.regs.r10 = BitVec.ofNat 64 d.pos
  widthWord : s.regs.r11 = BitVec.ofNat 64 d.width
  packedWord : wordAt (bytes s.mem) (localAt a.b 24) = d.suffix
  criticalWord : wordAt (bytes s.mem) (localAt a.b 16) = (if critical then 1 else 0)
  lo : s.regs.r8 = BitVec.ofNat 64 start
  hi : s.regs.r9 = BitVec.ofNat 64 d.stop

theorem readLocal (e : Loaded load a) {j : Nat} (hj : j+8 ≤ 32) {w : Address}
    (value : wordAt (bytes s.mem) (localAt a.b j) = w) :
    s.mem.readSize .q (localAt a.b j) = w :=
  (read_word _ _ (subvalid e.geometry.scratch (localCell e.geometry hj).1)).trans value

theorem keptLocal (e : Loaded load a) {j : Nat} (hj : j+8 ≤ 32)
    (h : Inserted os.profile a.b (bytes s.mem) (bytes t.mem) d) :
    wordAt (bytes t.mem) (localAt a.b j) = wordAt (bytes s.mem) (localAt a.b j) := by
  have := (localCell e.geometry hj).2.2
  exact ChangedWithin.word h.area (.inl (by unfold rowAddr;omega))

def insertLog (b : Buffers) (os : OS) (d : Target) : List Event :=
  [⟨b.entry + 671,4,[(.read,localAt b 0,8)]⟩,
   ⟨b.entry + 675,5,[(.read,localAt b 8,8)]⟩,
   ⟨b.entry + 680,4,[(.write,rowAt os.profile b d.count,2)]⟩,
   ⟨b.entry + 684,5,[(.write,rowAt os.profile b d.count + 2,2)]⟩,
   ⟨b.entry + 689,4,[]⟩]

theorem insertScope (e : Loaded load a) {d : Target} (cap : d.count < 292) :
    Scoped os.profile a.b (insertLog a.b os d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 671) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,localAt a.b 0,8) from .inr (.inr (Geometry.inStack (localCell g (by decide)).1))))) ?_
  refine Scoped.cons (g.observed (d := 675) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,localAt a.b 8,8) from .inr (.inr (Geometry.inStack (localCell g (by decide)).1))))) ?_
  refine Scoped.cons (g.observed (d := 680) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,rowAt os.profile a.b d.count,2) from .inr (cells g cap).1.scratch))) ?_
  refine Scoped.cons (g.observed (d := 684) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,rowAt os.profile a.b d.count + 2,2) from .inr (cells g cap).2.scratch))) ?_
  refine Scoped.cons (g.observed (d := 689) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem insert (e : Loaded load a) (c : Pending a s 671 d i critical)
    (vals : Values s 4 start d.stop) (cap : d.count < 292)
    (pos : d.pos < 2056) (len : d.width ≤ 2048) :
    ∃ t, Runs a (insertLog a.b os d) s t ∧ Inserted os.profile a.b (bytes s.mem) (bytes t.mem) d ∧
      Posted a t 693 d i start critical := by
  have b := c.ready
  have h := b.active
  obtain ⟨left,right⟩ := cells e.geometry cap
  have p := h.atPC
  let u161 := op4c8b1424 s
  have r160 := site160 e p
  have p161 : At a u161 675 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u162 := op4c8b5c2408 u161
  have r161 := site161 e p161
  have p162 : At a u162 680 := by
    refine ⟨?_,p161.live,p161.frame⟩
    change u161.rip + 5 = _
    rw [p161.pc,BitVec.add_assoc]
    rfl
  have ptr0 : s.regs.rsp+0 = localAt a.b 0 := by rw [h.stack];rfl
  have ptr8 : u161.regs.rsp+8 = localAt a.b 8 := by change s.regs.rsp+8 = _;rw [h.stack];rfl
  have lo : u162.regs.r10 = BitVec.ofNat 64 d.pos := by
    change s.mem.readSize .q (s.regs.rsp+0) = _
    rw [ptr0];exact readLocal (s := s) e (by decide) c.first
  have hi : u162.regs.r11 = BitVec.ofNat 64 d.width := by
    change u161.mem.readSize .q (u161.regs.rsp+8) = _
    rw [ptr8];exact readLocal (s := u161) e (by decide) c.widthWord
  have ptr162 : u162.regs.r15 = rowAt os.profile a.b d.count := b.table
  have value162 : u162.regs.r10 = BitVec.ofNat 64 d.pos := lo
  let u163 := op66458917 u162
  have r162 := site162 e p162
  obtain ⟨fr162,mem162⟩ := putHalf e (t := u163) (k := d.pos) left (by omega) p162.frame
    (by unfold u163 op66458917;rw [ptr162,value162])
  have p163 : At a u163 684 := by
    refine ⟨?_,p.live,fr162⟩
    change u162.rip + 4 = _
    rw [p162.pc,BitVec.add_assoc];rfl
  have ptr163 : u163.regs.r15 = rowAt os.profile a.b d.count := b.table
  have value163 : u163.regs.r11 = BitVec.ofNat 64 d.width := hi
  let u164 := op6645895f02 u163
  have r163 := site163 e p163
  obtain ⟨fr163,mem163⟩ := putHalf e (t := u164) (k := d.width) right (by omega) p163.frame
    (by unfold u164 op6645895f02;rw [ptr163,value163])
  have p164 : At a u164 689 := by
    refine ⟨?_,p.live,fr163⟩
    change u163.rip + 5 = _
    rw [p163.pc,BitVec.add_assoc];rfl
  let u165 := op4983c704 u164
  have r164 := site164 e p164
  have p165 : At a u165 693 := by
    refine ⟨?_,p164.live,p164.frame⟩
    change u164.rip + 4 = _
    rw [p164.pc,BitVec.add_assoc]
    rfl
  have run := r160.append (r161.append (r162.append (r163.append (r164))))
  simp only [observe,p.pc,p161.pc,p162.pc,p163.pc,p164.pc,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,Bool.false_eq_true,if_false,List.cons_append,List.nil_append] at run
  simp only [show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr8,ptr162,ptr163] at run
  have local0 : s.regs.rsp = localAt a.b 0 := by rw [←ptr0];exact (BitVec.add_zero _).symm
  rw [local0] at run
  have post : Inserted os.profile a.b (bytes s.mem) (bytes u165.mem) d := by
    change Inserted os.profile a.b (bytes s.mem) (bytes u164.mem) d
    rw [mem163,mem162]
    exact putRow _ _ _ pos len
  have bank := bank_update e h.bank (post.localChange cap)
  have live : Live a u165 693 := ⟨p165,h.stack,bank,h.ambient,h.out⟩
  have pack := (keptLocal (s := s) (t := u165) e (j := 24) (by decide) post).trans c.packedWord
  have crit := (keptLocal (s := s) (t := u165) e (j := 16) (by decide) post).trans c.criticalWord
  refine ⟨u165,run,post,⟨live,b.base,b.pos,b.stop,?_⟩,c.limit,
    lo,hi,pack,crit,vals.firstWord,vals.lastWord⟩
  change s.regs.r15+4 = _
  rw [b.table];exact rowNext _ _ _

end Quic.CertExts.X86_64
