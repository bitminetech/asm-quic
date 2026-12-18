import Proofs.QuicCertExtsRISCV64Exhausted

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Serialization

def descendLog (b : Buffers) : List Event := [⟨b.entry + 144,4,[]⟩,
   ⟨b.entry + 146,2,[]⟩]

theorem descendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (descendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 146) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem descend (e : Loaded load a) {i n tag x y : Nat}
    (c : Ready a s 144 i n) (v : Values s tag x y) :
    ∃ t, Runs a (descendLog a.b) s t ∧ Ready a t (prepOffset .oid 0) x n ∧
      HasWord t 20 (BitVec.ofNat 64 y) ∧ bytes a t = bytes a s := by
  have h := c.active
  have p : At (a := a) load s 144 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_add e p (by decide) (lhs := 0) (rhs := 15) (dst := 20)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl v.lastWord rfl
  rw [BitVec.zero_add] at r m
  let u := regStep load.actualEntry 144 s 20 (BitVec.ofNat 64 y)
  change At (a := a) load u 146 at m
  have value : HasWord u 14 (BitVec.ofNat 64 x) := v.firstWord.regKeep (by decide)
  obtain ⟨q,f⟩ := one_add e m (by decide) (lhs := 0) (rhs := 14) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl value rfl
  rw [BitVec.zero_add] at q f
  let t := regStep load.actualEntry 146 u 18 (BitVec.ofNat 64 x)
  have run := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,word_set (validReg _ (by decide)) _,?_,?_⟩,?_,rfl⟩
  · unfold descendLog
    rw [e.link.current];exact run
  · rw [e.link.current];exact f.pc
  · exact ((h.stack).regKeep (by decide)).regKeep (by decide)
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((c.base).regKeep (by decide)).regKeep (by decide)
  · exact ((c.stop).regKeep (by decide)).regKeep (by decide)
  · exact ((c.table).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)

def itemLog (b : Buffers)  (base : Nat) (body : Input) (pos : Nat) :=
  let pre := readLog b .item base body pos
  match next body pos with
  | none => pre
  | some h =>
    let tag := pre ++ (itemTagLog b).map Observation.step
    if h.tag = 0x30 then tag ++ (descendLog b).map Observation.step else tag

def oidLog (b : Buffers)  (base : Nat) (content : Input) :=
  let pre := readLog b .oid base content 0
  match next content 0 with
  | none => pre
  | some _ => pre ++ (oidTagLog b).map Observation.step

theorem itemBound (b : Buffers)  (base pos : Nat) (body : Input) :
    cost (itemLog b base body pos) ≤ 65 := by
  have read := readBound b .item base body pos
  have tag : (itemTagLog b).length = 2 := rfl
  have down : (descendLog b).length = 2 := rfl
  unfold itemLog
  dsimp only
  split
  · omega
  · split
    · rw [cost_append,cost_steps,cost_append,cost_steps];omega
    · rw [cost_append,cost_steps];omega

theorem oidBound (b : Buffers)  (base : Nat) (content : Input) :
    cost (oidLog b base content) ≤ 63 := by
  have read := readBound b .oid base content 0
  have tag : (oidTagLog b).length = 2 := rfl
  unfold oidLog
  dsimp only
  split
  · omega
  · rw [cost_append,cost_steps];omega

structure ItemEntry (a : Invocation) (s : RAMMachine) (base n : Nat) (item : Der.Header) : Prop where
  ready : Ready a s (prepOffset .oid 0) (base+ item.start) n
  limit : HasWord s 20 (BitVec.ofNat 64 (base+ item.stop))

structure OidEntry (a : Invocation) (s : RAMMachine) (base n : Nat) (item oid : Der.Header) : Prop where
  ready : Ready a s 186 (base+ item.start) n
  limit : HasWord s 20 (BitVec.ofNat 64 (base+ item.stop))
  values : Values s oid.tag.toNat (base+ item.start+oid.start) (base+ item.start+oid.stop)

def ItemResult (a : Invocation) (s : RAMMachine) (base n : Nat) : Option Der.Header → Prop
  | none => Live a s 562
  | some item => if item.tag = 0x30 then ItemEntry a s base n item else Live a s 562

def OidResult (a : Invocation) (s : RAMMachine) (base n : Nat) (item : Der.Header) : Option Der.Header → Prop
  | none => Live a s 562
  | some oid => if oid.tag = 6 then OidEntry a s base n item oid else Live a s 562

variable {base pos : Nat} {body : Input} {st : ScanState}

theorem itemRead (e : Loaded load a) (h : More a s base body pos st) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      (itemLog a.b (a.b.start+base) body pos) s t ∧
      (∀ z, next body pos = some z → Work .linuxRV a.b (bytes a s) (bytes a t)) ∧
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
    (scan : Scan .linuxRV a.b (original a) (bytes a s) a.input base body pos st)
    (pick : next body pos = some item)
    (h : ItemEntry a s (a.b.start+base) st.seen.length item) :
    let content := (item.value body).content
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      (oidLog a.b (a.b.start+base+ item.start) content) s t ∧
      (∀ z, next content 0 = some z → Work .linuxRV a.b (bytes a s) (bytes a t)) ∧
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
        exact ⟨r,(res.kept.chain kept).limit _ h.limit,vals⟩
      · rw [if_neg ok]
        rw [if_pos ok] at r
        exact r.active

end Quic.CertExts.RISCV64
