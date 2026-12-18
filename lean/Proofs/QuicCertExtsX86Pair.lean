import Proofs.QuicCertExtsX86Exhausted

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


open EthLib.Serialization

def descendLog (b : Buffers) : List Event := [⟨b.entry + 233,3,[]⟩,
   ⟨b.entry + 236,3,[]⟩]

theorem descendScope (e : Loaded load a) :
    Scoped os.profile a.b (descendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 233) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem descend (e : Loaded load a) {i n tag x y : Nat}
    (c : Ready a s 233 i n) (v : Values s tag x y) :
    ∃ t, Runs a (descendLog a.b) s t ∧ Ready a t (prepOffset .oid 0) x n ∧
      t.regs.r13 = BitVec.ofNat 64 y ∧ bytes t.mem = bytes s.mem := by
  have h := c.active
  have p := h.atPC
  let u56 := op4d89cd s
  have r55 := site55 e p
  have p56 : At a u56 236 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u57 := op4c89c5 u56
  have r56 := site56 e p56
  have p57 : At a u57 239 := by
    refine ⟨?_,p56.live,p56.frame⟩
    change u56.rip + 3 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have run := r55.append (r56)
  simp only [observe,p.pc,p56.pc,List.cons_append,List.nil_append] at run
  exact ⟨u57,run,⟨⟨p57,h.stack,h.bank,h.ambient,h.out⟩,c.base,v.firstWord,c.stop,c.table⟩,v.lastWord,rfl⟩

def itemLog (b : Buffers) (os : OS) (base : Nat) (body : Input) (pos : Nat) :=
  let pre := readLog b os .item base body pos
  match next body pos with
  | none => pre
  | some h =>
    let tag := pre ++ (itemTagLog b).map Observation.step
    if h.tag = 0x30 then tag ++ (descendLog b).map Observation.step else tag

def oidLog (b : Buffers) (os : OS) (base : Nat) (content : Input) :=
  let pre := readLog b os .oid base content 0
  match next content 0 with
  | none => pre
  | some _ => pre ++ (oidTagLog b).map Observation.step

theorem itemBound (b : Buffers) (os : OS) (base pos : Nat) (body : Input) :
    cost (itemLog b os base body pos) ≤ 65 := by
  have read := readBound b os .item base body pos
  have tag : (itemTagLog b).length = 2 := rfl
  have down : (descendLog b).length = 2 := rfl
  unfold itemLog
  dsimp only
  split
  · omega
  · split
    · rw [cost_append,cost_steps,cost_append,cost_steps];omega
    · rw [cost_append,cost_steps];omega

theorem oidBound (b : Buffers) (os : OS) (base : Nat) (content : Input) :
    cost (oidLog b os base content) ≤ 63 := by
  have read := readBound b os .oid base content 0
  have tag : (oidTagLog b).length = 2 := rfl
  unfold oidLog
  dsimp only
  split
  · omega
  · rw [cost_append,cost_steps];omega

structure ItemEntry (a : Invocation os) (s : Cpu) (base n : Nat) (item : Der.Header) : Prop where
  ready : Ready a s (prepOffset .oid 0) (base+ item.start) n
  limit : s.regs.r13 = BitVec.ofNat 64 (base+ item.stop)

structure OidEntry (a : Invocation os) (s : Cpu) (base n : Nat) (item oid : Der.Header) : Prop where
  ready : Ready a s 313 (base+ item.start) n
  limit : s.regs.r13 = BitVec.ofNat 64 (base+ item.stop)
  values : Values s oid.tag.toNat (base+ item.start+oid.start) (base+ item.start+oid.stop)

def ItemResult (a : Invocation os) (s : Cpu) (base n : Nat) : Option Der.Header → Prop
  | none => Live a s 864
  | some item => if item.tag = 0x30 then ItemEntry a s base n item else Live a s 864

def OidResult (a : Invocation os) (s : Cpu) (base n : Nat) (item : Der.Header) : Option Der.Header → Prop
  | none => Live a s 864
  | some oid => if oid.tag = 6 then OidEntry a s base n item oid else Live a s 864

variable {base pos : Nat} {body : Input} {st : ScanState}

theorem itemRead (e : Loaded load a) (h : More a s base body pos st) :
    ∃ t, Route engine os.profile a.b (children os a.callee)
      (itemLog a.b os (a.b.start+base) body pos) s t ∧
      (∀ z, next body pos = some z → Work os.profile a.b (bytes s.mem) (bytes t.mem)) ∧
      ItemResult a t (a.b.start+base) st.seen.length (next body pos) := by
  have hfit : a.b.start+base+body.size = a.b.start+a.input.size := by rw [Nat.add_assoc,h.scan.fits]
  obtain ⟨u,read,res⟩ := readNext e .item h.scan.bytes h.scan.position h.ready (by rw [hfit];exact h.ready.stop)
  unfold itemLog
  dsimp only
  cases pick : next body pos with
  | none =>
    rw [pick] at res
    exact ⟨u,read,(by intro z eq;cases eq),res⟩
  | some item =>
    dsimp only
    rw [pick,ReadResult] at res
    obtain ⟨v,path,r,_,same,vals⟩ := itemTag e res.ready res.fields (item.tag ≠ 0x30) (tagNe _ 0x30)
    have tag := read.append (.block path (itemTagScope e))
    by_cases ok : item.tag = 0x30
    · rw [if_pos ok]
      rw [if_neg (show ¬ item.tag ≠ 0x30 from fun h => h ok)] at r
      obtain ⟨t,step,ready,limit,eq⟩ := descend e r vals
      refine ⟨t,.append tag (.block step (descendScope e)),?_,?_⟩
      · intro _ _;rw [eq,same];exact res.delta.area
      · rw [ItemResult,if_pos ok];exact ⟨ready,limit⟩
    · rw [if_neg ok]
      rw [if_pos ok] at r
      refine ⟨v,tag,?_,?_⟩
      · intro _ _;rw [same];exact res.delta.area
      · rw [ItemResult,if_neg ok];exact r.active

set_option linter.constructorNameAsVariable false in
theorem oidRead (e : Loaded load a) {item : Der.Header}
    (scan : Scan os.profile a.b (original a) (bytes s.mem) a.input base body pos st)
    (pick : next body pos = some item)
    (h : ItemEntry a s (a.b.start+base) st.seen.length item) :
    let content := (item.value body).content
    ∃ t, Route engine os.profile a.b (children os a.callee)
      (oidLog a.b os (a.b.start+base+ item.start) content) s t ∧
      (∀ z, next content 0 = some z → Work os.profile a.b (bytes s.mem) (bytes t.mem)) ∧
      OidResult a t (a.b.start+base) st.seen.length item (next content 0) := by
  have lim : body.size ≤ 2048 := by have := e.source.limit;have := scan.fits;omega
  have fit : a.b.start+base+ item.start+(item.value body).content.size = a.b.start+base+ item.stop := by
    have := (next_bounds lim pick).2.2.1
    rw [(sizes lim pick).2];omega
  obtain ⟨u,read,res⟩ := readNext e .oid (scan.bytes.value lim pick) (Nat.zero_le _) h.ready
    (by rw [fit];exact h.limit)
  dsimp only
  unfold oidLog
  dsimp only
  cases header : next (item.value body).content 0 with
  | none =>
    rw [header] at res
    exact ⟨u,read,(by intro z eq;cases eq),res⟩
  | some oid =>
    rw [header,ReadResult] at res
    obtain ⟨t,path,r,kept,same,vals⟩ := oidTag e res.ready res.fields (oid.tag ≠ 6) (tagNe _ 6)
    refine ⟨t,.append read (.block path (oidTagScope e)),?_,?_⟩
    · intro _ _;rw [same];exact res.delta.area
    · rw [OidResult]
      by_cases ok : oid.tag = 6
      · rw [if_pos ok]
        rw [if_neg (show ¬ oid.tag ≠ 6 from fun h => h ok)] at r
        exact ⟨r,(res.kept.chain kept).limit.trans h.limit,vals⟩
      · rw [if_neg ok]
        rw [if_pos ok] at r
        exact r.active

end Quic.CertExts.X86_64
