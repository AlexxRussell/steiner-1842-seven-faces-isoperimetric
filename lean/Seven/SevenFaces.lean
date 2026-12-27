import Seven.Complete
import Seven.Facets

/-!
# Steiner's pentagonal prism problem

The minimum is taken over all compact intersections of seven half-spaces
with interior and pairwise distinct unit normals. There is no hypothesis
on the combinatorial type. Surface area is the inner Minkowski content.
-/
open Real
noncomputable section
namespace Seven

theorem seven_faces (K : Set Space) (h : SevenPlanes K) :
    SurfaceLimit K (surface K) ∧ 0 < vol3 K ∧
    270*tan (π/5) * vol3 K ^ 2 ≤ surface K ^ 3 ∧
    (surface K ^ 3 = 270*tan (π/5) * vol3 K ^ 2 ↔ IsOptimalPrism K) :=
  geometric_solution local_certified h

theorem steiner_pentagonal_prism (V : ℝ) (hV : 0 < V) :
    ∃ P : Set Space, SevenPlanes P ∧ IsOptimalPrism P ∧ vol3 P = V ∧
      ∀ K : Set Space, SevenPlanes K → vol3 K = V →
      surface P ≤ surface K ∧ (surface P = surface K ↔ IsOptimalPrism K) :=
  at_volume local_certified hV

theorem fixed_surface_area (F : ℝ) (hF : 0 < F) :
    ∃ P : Set Space, SevenPlanes P ∧ IsOptimalPrism P ∧ surface P = F ∧
      ∀ K : Set Space, SevenPlanes K → surface K = F →
      vol3 K ≤ vol3 P ∧ (vol3 K = vol3 P ↔ IsOptimalPrism K) :=
  at_area local_certified hF

theorem planar_seven_faces (p : Label → Space) (b : Label → ℝ)
    (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hp : IsCompact (body p b)) (hn : (interior (body p b)).Nonempty) :
    270*tan (π/5)*vol3 (body p b)^2 ≤ facetArea p b ^ 3 ∧
    (facetArea p b ^ 3 = 270*tan (π/5)*vol3 (body p b)^2 ↔ IsOptimalPrism (body p b)) :=
  planar_bound local_certified p b hu hi hp hn

theorem steiner_seven_facets (F : ℝ) (hF : 0 < F) :
    ∃ P : Set Space, SevenFacets P ∧ IsOptimalPrism P ∧ surface P = F ∧
      ∀ K : Set Space, SevenFacets K → surface K = F →
      vol3 K ≤ vol3 P ∧ (vol3 K = vol3 P ↔ IsOptimalPrism K) :=
  optimal_facets local_certified hF

end Seven

#print axioms Seven.planar_seven_faces
#print axioms Seven.steiner_seven_facets
#print axioms Seven.fixed_surface_area

#print axioms Seven.seven_faces
#print axioms Seven.steiner_pentagonal_prism
