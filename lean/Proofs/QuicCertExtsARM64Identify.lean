import Proofs.QuicCertExtsARM64Insert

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

def hostLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 552,4,[]⟩,
   ⟨b.entry + 556,4,[]⟩]

theorem hostLengthScope (e : Loaded load a) :
    Scoped os.profile a.b (hostLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 552) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 556) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hostLength (e : Loaded load a) (c : Posted a s 552 d i start critical) (len : d.width ≤ 2048) :
    ∃ t, Runs a (hostLengthLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if d.width ≠ 10 then 632 else 560) d i start critical := by
  have h := c.ready.active
  have cmp : (BitVec.ofNat 64 d.width ≠ 10#64) ↔ d.width ≠ 10 :=
    not_congr (natWord (j := 10) (by omega) (by decide))
  have p := h.atPC
  let u139 := opf1002b5f s
  have r138 := site138 e p
  have p139 : At a u139 556 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site139 e p139
  have flag : ConditionHolds .NE u139.pstate = decide (d.width ≠ 10) := by
    unfold u139 opf1002b5f
    dsimp only
    rw [different,c.widthWord]
    exact decide_eq_decide.mpr cmp
  let dest := a.b.entry + BitVec.ofNat 64 (if d.width ≠ 10 then 632 else 560)
  let u := {u139 with pc := dest}
  have jump : op54000261 u139 = u := by
    unfold op54000261 u dest
    rw [flag,p139.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r138.append (q)
  have live : Live a u (if d.width ≠ 10 then 632 else 560) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

def hostSuffixLog (b : Buffers) : List Event :=
  [⟨b.entry + 560,4,[]⟩,
   ⟨b.entry + 564,4,[]⟩,
   ⟨b.entry + 568,4,[]⟩,
   ⟨b.entry + 572,4,[]⟩,
   ⟨b.entry + 576,4,[]⟩,
   ⟨b.entry + 580,4,[]⟩]

theorem hostSuffixScope (e : Loaded load a) :
    Scoped os.profile a.b (hostSuffixLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 560) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 564) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 568) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 572) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 576) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 580) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hostSuffix (e : Loaded load a) (c : Posted a s 560 d i start critical) :
    ∃ t, Runs a (hostSuffixLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if d.suffix ≠ 73185158820921601#64 then 632 else 584) d i start critical := by
  have h := c.ready.active
  have p := h.atPC
  let u141 := opd2802029 s
  have r140 := site140 e p
  have p141 : At a u141 564 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r141 := site141 e p141
  let u142 := {u141 with regs := u141.regs.write 9 (2723807489#64), pc := u141.pc + 4}
  have imm141 : reg u141 9 = 257#64 := rfl
  have e141 : opf2b44b49 u141 = u142 := by
    have bits : ((257#64 &&& ~~~(65535#64 <<< 16)) ||| (41562#64 <<< 16)) = 2723807489#64 := by decide +kernel
    unfold opf2b44b49 u142
    rw [imm141,bits]
  rw [e141] at r141
  have p142 : At a u142 568 := by
    refine ⟨?_,p141.live,p141.frame⟩
    change u141.pc + 4 = _
    rw [p141.pc,BitVec.add_assoc]
    rfl
  have r142 := site142 e p142
  let u143 := {u142 with regs := u142.regs.write 9 (1664876151041#64), pc := u142.pc + 4}
  have imm142 : reg u142 9 = 2723807489#64 := rfl
  have e142 : opf2c03069 u142 = u143 := by
    have bits : ((2723807489#64 &&& ~~~(65535#64 <<< 32)) ||| (387#64 <<< 32)) = 1664876151041#64 := by decide +kernel
    unfold opf2c03069 u143
    rw [imm142,bits]
  rw [e142] at r142
  have p143 : At a u143 572 := by
    refine ⟨?_,p142.live,p142.frame⟩
    change u142.pc + 4 = _
    rw [p142.pc,BitVec.add_assoc]
    rfl
  have r143 := site143 e p143
  let u144 := {u143 with regs := u143.regs.write 9 (73185158820921601#64), pc := u143.pc + 4}
  have imm143 : reg u143 9 = 1664876151041#64 := rfl
  have e143 : opf2e02089 u143 = u144 := by
    have bits : ((1664876151041#64 &&& ~~~(65535#64 <<< 48)) ||| (260#64 <<< 48)) = 73185158820921601#64 := by decide +kernel
    unfold opf2e02089 u144
    rw [imm143,bits]
  rw [e143] at r143
  have p144 : At a u144 576 := by
    refine ⟨?_,p143.live,p143.frame⟩
    change u143.pc + 4 = _
    rw [p143.pc,BitVec.add_assoc]
    rfl
  let u145 := opeb09039f u144
  have r144 := site144 e p144
  have p145 : At a u145 580 := by
    refine ⟨?_,p144.live,p144.frame⟩
    change u144.pc + 4 = _
    rw [p144.pc,BitVec.add_assoc]
    rfl
  have q := site145 e p145
  have flag : ConditionHolds .NE u145.pstate = decide (d.suffix ≠ 73185158820921601#64) := by
    have bits : reg u144 9 = 73185158820921601#64 := by rfl
    unfold u145 opeb09039f
    dsimp only
    have kept : reg u144 28 = d.suffix := c.packedWord
    rw [different,bits,kept]
  let dest := a.b.entry + BitVec.ofNat 64 (if d.suffix ≠ 73185158820921601#64 then 632 else 584)
  let u := {u145 with pc := dest}
  have jump : op540001a1 u145 = u := by
    unfold op540001a1 u dest
    rw [flag,p145.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r140.append (r141.append (r142.append (r143.append (r144.append (q)))))
  have live : Live a u (if d.suffix ≠ 73185158820921601#64 then 632 else 584) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

def optionalLog (b : Buffers) : List Event :=
  [⟨b.entry + 632,4,[]⟩]

theorem optionalScope (e : Loaded load a) :
    Scoped os.profile a.b (optionalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 632) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem optional (e : Loaded load a) (c : Posted a s 632 d i start critical) :
    ∃ t, Runs a (optionalLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if critical = false then 704 else 636) d i start critical := by
  have h := c.ready.active
  have p := h.atPC
  have q := site158 e p
  have flag : (reg s 27 == 0#64) = decide (critical = false) := by
    rw [c.criticalWord];cases critical <;> rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if critical = false then 704 else 636)
  let u := {s with pc := dest}
  have jump : opb400025b s = u := by
    unfold opb400025b u dest
    rw [flag,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  have live : Live a u (if critical = false then 704 else 636) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

def standardLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 636,4,[]⟩,
   ⟨b.entry + 640,4,[]⟩]

theorem standardLengthScope (e : Loaded load a) :
    Scoped os.profile a.b (standardLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 636) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 640) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem standardLength (e : Loaded load a) (c : Posted a s 636 d i start critical) (len : d.width ≤ 2048) :
    ∃ t, Runs a (standardLengthLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if d.width ≠ 3 then 728 else 644) d i start critical := by
  have h := c.ready.active
  have cmp : (BitVec.ofNat 64 d.width ≠ 3#64) ↔ d.width ≠ 3 :=
    not_congr (natWord (j := 3) (by omega) (by decide))
  have p := h.atPC
  let u160 := opf1000f5f s
  have r159 := site159 e p
  have p160 : At a u160 640 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site160 e p160
  have flag : ConditionHolds .NE u160.pstate = decide (d.width ≠ 3) := by
    unfold u160 opf1000f5f
    dsimp only
    rw [different,c.widthWord]
    exact decide_eq_decide.mpr cmp
  let dest := a.b.entry + BitVec.ofNat 64 (if d.width ≠ 3 then 728 else 644)
  let u := {u160 with pc := dest}
  have jump : op540002c1 u160 = u := by
    unfold op540002c1 u dest
    rw [flag,p160.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r159.append (q)
  have live : Live a u (if d.width ≠ 3 then 728 else 644) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

end Quic.CertExts.ARM64
