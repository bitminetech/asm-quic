import Proofs.QuicHkdfExtractARM64Moving
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


theorem reg_next (v : State) (a : Address) (i : BitVec 5) :
    reg {v with pc := a} i = reg v i := rfl

def testLog38 (base : Address) : List Event := [⟨base+152,4,[]⟩]

theorem test38 (e : Entry os base s) (h : At base s t 152) :
    ∃ v, Path (win os) base t (testLog38 base) v ∧
      At base s v (if (reg s 0) = 0 then 256 else 156) ∧ v.mem = t.mem := by
  have p := one (s:=t) (k:=38) (h.fixed.code e) (by decide) h.pc h.live (dec38 (win os)) (op38_eq _ _)
  refine ⟨op38 t,p,?_⟩
  have pc : t.pc = base+152 := h.pc
  unfold op38
  rw [h.salt]
  simp only [beq_iff_eq]
  split <;> exact ⟨⟨by change t.pc+_ = _;rw [pc,BitVec.add_assoc];rfl,
    h.live,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,rfl⟩

def checkLog39 (base : Address) (s : State) : List Event :=
  [⟨base+156,4,[]⟩,
   ⟨base+160,4,[]⟩,
   ⟨base+164,4,[]⟩,
   ⟨base+168,4,[(.write,work s+368,8)]⟩,
   ⟨base+172,4,[]⟩,
   ⟨base+176,4,[(.write,work s+376,8)]⟩,
   ⟨base+180,4,[]⟩,
   ⟨base+184,4,[]⟩,
   ⟨base+188,4,[]⟩]

theorem check39 (e : Entry os base s) (h : At base s t 156) (hd : Headers s t.mem) :
    ∃ u, Path (win os) base t (checkLog39 base s) u ∧
      Armed base s u (reg s 0) 840 (if both s 840 (reg s 0) then 48 else 52) ∧
      Headers s u.mem ∧ ∀ i < 32, u.mem.read8 (atByte (spot s 896) i) =
        t.mem.read8 (atByte (spot s 896) i) := by
  let z39 := t
  have pc39 : z39.pc = base+156 := h.pc
  have sp := h.sp
  have f39 := h.fixed
  have p39 := one (s:=z39) (k:=39) (f39.code e) (by decide) pc39 h.live (dec39 (win os))
    (op39_eq _ z39)
  let z40 := op39 z39
  have pc40 : z40.pc = base+160 := by
    change z39.pc+4 = _
    rw [pc39,BitVec.add_assoc];rfl
  have p40 := one (s:=z40) (k:=40) (f39.code e) (by decide) pc40 h.live (dec40 (win os))
    (op40_eq _ z40)
  let z41 := op40 z40
  have pc41 : z41.pc = base+164 := by
    change z40.pc+4 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p41 := one (s:=z41) (k:=41) (f39.code e) (by decide) pc41 h.live (dec41 (win os))
    (op41_eq _ z41)
  let z42 := op41 z41
  have pc42 : z42.pc = base+168 := by
    change z41.pc+4 = _
    rw [pc41,BitVec.add_assoc];rfl
  have sp42 : z42.sp = work s := sp
  have a42 : z42.sp+368 = spot s 1184 := by
    rw [sp42];exact workAdd s 368
  have g42 : z42.mem.canWrite (z42.sp+368) 8 = true := by
    rw [a42];exact f39.permit e (by decide)
  have p42 := one (s:=z42) (k:=42) (f39.code e) (by decide) pc42 h.live (dec42 (win os))
    (op42_eq _ z42 (workAlign e sp42) g42)
  change Path (win os) base z42 [⟨base+168,4,[(.write,z42.sp+368,8)]⟩] _ at p42
  rw [sp42] at p42
  let z43 := op42 z42
  have pc43 : z43.pc = base+172 := by
    change z42.pc+4 = _
    rw [pc42,BitVec.add_assoc];rfl
  have mem43 : z43.mem = z39.mem.write64 (spot s 1184) (32) := by
    rw [← a42];rfl
  have d43 : Changed s 1184 8 z39.mem z43.mem := by
    rw [mem43];exact stored e _ _ (by decide)
  have f43 : Local s z43.mem := f39.next e d43 (by decide) (by decide) (by decide)
  have p43 := one (s:=z43) (k:=43) (f43.code e) (by decide) pc43 h.live (dec43 (win os))
    (op43_eq _ z43)
  let z44 := op43 z43
  have pc44 : z44.pc = base+176 := by
    change z43.pc+4 = _
    rw [pc43,BitVec.add_assoc];rfl
  have sp44 : z44.sp = work s := sp
  have a44 : z44.sp+376 = spot s 1192 := by
    rw [sp44];exact workAdd s 376
  have g44 : z44.mem.canWrite (z44.sp+376) 8 = true := by
    rw [a44];exact f43.permit e (by decide)
  have p44 := one (s:=z44) (k:=44) (f43.code e) (by decide) pc44 h.live (dec44 (win os))
    (op44_eq _ z44 (workAlign e sp44) g44)
  change Path (win os) base z44 [⟨base+176,4,[(.write,z44.sp+376,8)]⟩] _ at p44
  rw [sp44] at p44
  let z45 := op44 z44
  have pc45 : z45.pc = base+180 := by
    change z44.pc+4 = _
    rw [pc44,BitVec.add_assoc];rfl
  have mem45 : z45.mem = z44.mem.write64 (spot s 1192) ((reg z44 2).setWidth 64) := by
    exact congrArg (fun p => z44.mem.write64 p ((reg z44 2).setWidth 64)) a44
  have d45 : Changed s 1192 8 z43.mem z45.mem := by
    rw [mem45];exact stored e _ _ (by decide)
  have f45 : Local s z45.mem := f43.next e d45 (by decide) (by decide) (by decide)
  have p45 := one (s:=z45) (k:=45) (f45.code e) (by decide) pc45 h.live (dec45 (win os))
    (op45_eq _ z45)
  let z46 := op45 z45
  have pc46 : z46.pc = base+184 := by
    change z45.pc+4 = _
    rw [pc45,BitVec.add_assoc];rfl
  have p46 := one (s:=z46) (k:=46) (f45.code e) (by decide) pc46 h.live (dec46 (win os))
    (op46_eq _ z46)
  let z47 := op46 z46
  have pc47 : z47.pc = base+188 := by
    change z46.pc+4 = _
    rw [pc46,BitVec.add_assoc];rfl
  have p47 := one (s:=z47) (k:=47) (f45.code e) (by decide) pc47 h.live (dec47 (win os))
    (op47_eq _ z47)
  let z48 := op47 z47
  have src : reg z47 1 = (reg s 0) := h.salt
  have dst : reg z47 0 = spot s 840 := by
    change t.sp+24 = _
    rw [sp];exact workAdd s 24
  have branch : ConditionHolds .NE z47.pstate = (!both s 840 (reg s 0)) := by
    have msk : reg z46 2 = reg z47 0 ||| reg z47 1 := rfl
    change (!(reg z46 2 &&& 7#64 == 0)) = _
    rw [msk,src,dst];rfl
  let out := {z47 with pc := atByte base (4*(if both s 840 (reg s 0) then 48 else 52))}
  have eq : z48 = out := by
    unfold z48 op47 out
    rw [branch,pc47,BitVec.add_assoc,BitVec.add_assoc]
    cases both s 840 (reg s 0) <;> rfl
  have run : Path (win os) base t (checkLog39 base s) z48 := p39.trans (p40.trans (p41.trans (p42.trans (p43.trans (p44.trans (p45.trans (p46.trans (p47))))))))
  rw [eq] at run
  have a' := hd.keep e d43 (by decide) (by decide) (by decide)
  refine ⟨out,run,⟨⟨rfl,h.live,h.sp,h.salt,h.ikm,h.dst,f45⟩,(reg_next _ _ _).trans src,(reg_next _ _ _).trans dst,?_⟩,
    a'.keep e d45 (by decide) (by decide) (by decide),?_⟩
  · change z45.mem.read64 (spot s 1184) = _
    rw [wordKept e d45 (by decide) (by decide) (by decide),mem43,word_roundtrip]
  · intro i hi
    exact (d45.delta.payload (k:=896) e.stack (by decide) (by decide) (by decide) i hi).trans
      (d43.delta.payload e.stack (by decide) (by decide) (by decide) i hi)

def testLog64 (base : Address) : List Event := [⟨base+256,4,[]⟩]

theorem test64 (e : Entry os base s) (h : At base s t 256) :
    ∃ v, Path (win os) base t (testLog64 base) v ∧
      At base s v (if (reg s 1) = 0 then 360 else 260) ∧ v.mem = t.mem := by
  have p := one (s:=t) (k:=64) (h.fixed.code e) (by decide) h.pc h.live (dec64 (win os)) (op64_eq _ _)
  refine ⟨op64 t,p,?_⟩
  have pc : t.pc = base+256 := h.pc
  unfold op64
  rw [h.ikm]
  simp only [beq_iff_eq]
  split <;> exact ⟨⟨by change t.pc+_ = _;rw [pc,BitVec.add_assoc];rfl,
    h.live,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,rfl⟩

def checkLog65 (base : Address) (s : State) : List Event :=
  [⟨base+260,4,[]⟩,
   ⟨base+264,4,[]⟩,
   ⟨base+268,4,[]⟩,
   ⟨base+272,4,[(.write,work s+368,8)]⟩,
   ⟨base+276,4,[]⟩,
   ⟨base+280,4,[(.write,work s+376,8)]⟩,
   ⟨base+284,4,[]⟩,
   ⟨base+288,4,[]⟩,
   ⟨base+292,4,[]⟩]

theorem check65 (e : Entry os base s) (h : At base s t 260) (hd : Headers s t.mem) :
    ∃ u, Path (win os) base t (checkLog65 base s) u ∧
      Armed base s u (reg s 1) 896 (if both s 896 (reg s 1) then 74 else 78) ∧
      Headers s u.mem ∧ ∀ i < 32, u.mem.read8 (atByte (spot s 840) i) =
        t.mem.read8 (atByte (spot s 840) i) := by
  let z65 := t
  have pc65 : z65.pc = base+260 := h.pc
  have sp := h.sp
  have f65 := h.fixed
  have p65 := one (s:=z65) (k:=65) (f65.code e) (by decide) pc65 h.live (dec65 (win os))
    (op65_eq _ z65)
  let z66 := op65 z65
  have pc66 : z66.pc = base+264 := by
    change z65.pc+4 = _
    rw [pc65,BitVec.add_assoc];rfl
  have p66 := one (s:=z66) (k:=66) (f65.code e) (by decide) pc66 h.live (dec66 (win os))
    (op66_eq _ z66)
  let z67 := op66 z66
  have pc67 : z67.pc = base+268 := by
    change z66.pc+4 = _
    rw [pc66,BitVec.add_assoc];rfl
  have p67 := one (s:=z67) (k:=67) (f65.code e) (by decide) pc67 h.live (dec67 (win os))
    (op67_eq _ z67)
  let z68 := op67 z67
  have pc68 : z68.pc = base+272 := by
    change z67.pc+4 = _
    rw [pc67,BitVec.add_assoc];rfl
  have sp68 : z68.sp = work s := sp
  have a68 : z68.sp+368 = spot s 1184 := by
    rw [sp68];exact workAdd s 368
  have g68 : z68.mem.canWrite (z68.sp+368) 8 = true := by
    rw [a68];exact f65.permit e (by decide)
  have p68 := one (s:=z68) (k:=68) (f65.code e) (by decide) pc68 h.live (dec68 (win os))
    (op68_eq _ z68 (workAlign e sp68) g68)
  change Path (win os) base z68 [⟨base+272,4,[(.write,z68.sp+368,8)]⟩] _ at p68
  rw [sp68] at p68
  let z69 := op68 z68
  have pc69 : z69.pc = base+276 := by
    change z68.pc+4 = _
    rw [pc68,BitVec.add_assoc];rfl
  have mem69 : z69.mem = z65.mem.write64 (spot s 1184) (32) := by
    rw [← a68];rfl
  have d69 : Changed s 1184 8 z65.mem z69.mem := by
    rw [mem69];exact stored e _ _ (by decide)
  have f69 : Local s z69.mem := f65.next e d69 (by decide) (by decide) (by decide)
  have p69 := one (s:=z69) (k:=69) (f69.code e) (by decide) pc69 h.live (dec69 (win os))
    (op69_eq _ z69)
  let z70 := op69 z69
  have pc70 : z70.pc = base+280 := by
    change z69.pc+4 = _
    rw [pc69,BitVec.add_assoc];rfl
  have sp70 : z70.sp = work s := sp
  have a70 : z70.sp+376 = spot s 1192 := by
    rw [sp70];exact workAdd s 376
  have g70 : z70.mem.canWrite (z70.sp+376) 8 = true := by
    rw [a70];exact f69.permit e (by decide)
  have p70 := one (s:=z70) (k:=70) (f69.code e) (by decide) pc70 h.live (dec70 (win os))
    (op70_eq _ z70 (workAlign e sp70) g70)
  change Path (win os) base z70 [⟨base+280,4,[(.write,z70.sp+376,8)]⟩] _ at p70
  rw [sp70] at p70
  let z71 := op70 z70
  have pc71 : z71.pc = base+284 := by
    change z70.pc+4 = _
    rw [pc70,BitVec.add_assoc];rfl
  have mem71 : z71.mem = z70.mem.write64 (spot s 1192) ((reg z70 2).setWidth 64) := by
    exact congrArg (fun p => z70.mem.write64 p ((reg z70 2).setWidth 64)) a70
  have d71 : Changed s 1192 8 z69.mem z71.mem := by
    rw [mem71];exact stored e _ _ (by decide)
  have f71 : Local s z71.mem := f69.next e d71 (by decide) (by decide) (by decide)
  have p71 := one (s:=z71) (k:=71) (f71.code e) (by decide) pc71 h.live (dec71 (win os))
    (op71_eq _ z71)
  let z72 := op71 z71
  have pc72 : z72.pc = base+288 := by
    change z71.pc+4 = _
    rw [pc71,BitVec.add_assoc];rfl
  have p72 := one (s:=z72) (k:=72) (f71.code e) (by decide) pc72 h.live (dec72 (win os))
    (op72_eq _ z72)
  let z73 := op72 z72
  have pc73 : z73.pc = base+292 := by
    change z72.pc+4 = _
    rw [pc72,BitVec.add_assoc];rfl
  have p73 := one (s:=z73) (k:=73) (f71.code e) (by decide) pc73 h.live (dec73 (win os))
    (op73_eq _ z73)
  let z74 := op73 z73
  have src : reg z73 1 = (reg s 1) := h.ikm
  have dst : reg z73 0 = spot s 896 := by
    change t.sp+80 = _
    rw [sp];exact workAdd s 80
  have branch : ConditionHolds .NE z73.pstate = (!both s 896 (reg s 1)) := by
    have msk : reg z72 2 = reg z73 0 ||| reg z73 1 := rfl
    change (!(reg z72 2 &&& 7#64 == 0)) = _
    rw [msk,src,dst];rfl
  let out := {z73 with pc := atByte base (4*(if both s 896 (reg s 1) then 74 else 78))}
  have eq : z74 = out := by
    unfold z74 op73 out
    rw [branch,pc73,BitVec.add_assoc,BitVec.add_assoc]
    cases both s 896 (reg s 1) <;> rfl
  have run : Path (win os) base t (checkLog65 base s) z74 := p65.trans (p66.trans (p67.trans (p68.trans (p69.trans (p70.trans (p71.trans (p72.trans (p73))))))))
  rw [eq] at run
  have a' := hd.keep e d69 (by decide) (by decide) (by decide)
  refine ⟨out,run,⟨⟨rfl,h.live,h.sp,h.salt,h.ikm,h.dst,f71⟩,(reg_next _ _ _).trans src,(reg_next _ _ _).trans dst,?_⟩,
    a'.keep e d71 (by decide) (by decide) (by decide),?_⟩
  · change z71.mem.read64 (spot s 1184) = _
    rw [wordKept e d71 (by decide) (by decide) (by decide),mem69,word_roundtrip]
  · intro i hi
    exact (d71.delta.payload (k:=840) e.stack (by decide) (by decide) (by decide) i hi).trans
      (d69.delta.payload e.stack (by decide) (by decide) (by decide) i hi)

end Quic.HkdfExtract.ARM64
