# Degrees of the closed points of X_1(37) above the two non-cuspidal rational points of X_0(37)
# (j = -7*11^3 and j = -7*137^3*2083^3): factor the kernel polynomial of the rational 37-isogeny.
for j in [-7*11^3, -7*137^3*2083^3]:
    E = EllipticCurve(j=QQ(j))
    isos = E.isogenies_prime_degree(37)
    for phi in isos:
        f = phi.kernel_polynomial()
        print("j =", factor(j), " deg kernel poly", f.degree(), " factor degrees", sorted([g.degree() for g, e in f.factor()]))
    print(" v5(j) =", QQ(j).valuation(5), " v5(j-1728) =", QQ(j-1728).valuation(5))
